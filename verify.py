"""Fresh source verification with an existing Lean 4.19.0 + mathlib installation.
Run from this project. No output is written to the dependency checkout.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, sys, re, argparse, subprocess, tempfile, hashlib, json

def main():
    root = Path(__file__).resolve().parent
    os.chdir(root)
    ap = argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=Path('.lake/packages'))
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--jobs',type=int,default=3)
    args = ap.parse_args()
    manifest = json.loads(Path('lake-manifest.json').read_text(encoding='utf-8'))
    lib = []
    out = Path('audit')
    out.mkdir(exist_ok=True)
    tmp = root/'tmp'
    tmp.mkdir(exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix='fresh-',dir=tmp))
    env = dict(os.environ, TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp), GIT_OPTIONAL_LOCKS="0")
    for dep in manifest['packages']:
        path = args.packages.resolve()/dep['name']
        rev = subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True,env=env).strip()
        if rev != dep['rev']: raise RuntimeError(f"{dep['name']} checkout {rev} differs from lockfile")
        build = path/'.lake/build/lib/lean'
        if build.exists(): lib.append(str(build))
    env['LEAN_PATH']=os.pathsep.join([str(fresh)]+lib)
    version=subprocess.check_output([args.lean,'--version'],text=True,env=env).strip()
    if 'version 4.19.0,' not in version: raise RuntimeError(version)
    files=sorted([*root.glob('*.lean'),*(root/'Polygon').glob('*.lean')])
    src={'.'.join(f.relative_to(root).with_suffix('').parts):f.relative_to(root) for f in files}
    def hashes():
        return {f.as_posix():hashlib.sha256(f.read_bytes()).hexdigest() for f in src.values()}
    inputs=hashes()
    deps={}
    for mod,f in src.items():
        s=f.read_text(encoding='utf-8-sig')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|run_tac|extern)\b',s):
            raise RuntimeError('Review unexpected declaration in '+str(f))
        deps[mod]={m for m in re.findall(r'^import\s+(\S+)',s,re.M) if not m.startswith('Mathlib.')}
        if not deps[mod].issubset(src): raise RuntimeError((mod,deps[mod]-src.keys()))
    def compile_mod(mod):
        f=src[mod]
        target=fresh/f.with_suffix('.olean')
        target.parent.mkdir(exist_ok=True,parents=True)
        cmd=[args.lean,'-j2','-DautoImplicit=false','-DwarningAsError=true','-o',str(target),f.as_posix()]
        p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         encoding='utf-8',errors='replace')
        if p.returncode != 0 or not target.exists(): raise RuntimeError(mod+'\n'+p.stdout)
        return p.stdout
    done={}
    stack={}
    print(version,flush=True)
    print('Fresh build of',len(src),'source modules',flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done)<len(src):
            for mod in sorted(deps):
                if mod not in done and mod not in stack.values() and deps[mod].issubset(done):
                    stack[pool.submit(compile_mod,mod)]=mod
            if not stack: raise RuntimeError('Dependency cycle')
            for fut in wait(stack,return_when=FIRST_COMPLETED).done:
                m=stack.pop(fut)
                done[m]=fut.result()
                print(len(done),m,'OK',flush=True)
    if hashes()!=inputs: raise RuntimeError('Sources changed during build')
    names=re.findall(r'^#print axioms ([\w.]+)$', Path('Audit.lean').read_text(encoding='utf-8'), re.M)
    required = {'Polygon.coulomb_polygon', 'Polygon.placed_polygon', 'Polygon.Riesz.riesz_polygon',
                'Polygon.Riesz.manuscript_theorem', 'Polygon.Riesz.transfer_kernel',
                'Polygon.Riesz.morse_index', 'Polygon.Riesz.operator_abel', 'Polygon.Riesz.angular_lemma',
                'Polygon.ratio_strictMonoOn', 'Polygon.Riesz.center_expansion'}
    if len(set(names)) != 49 or not required.issubset(names):
        raise RuntimeError('Unexpected set of manuscript declarations')
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for name in names:
        prefix=f"'{name}' depends on axioms: "
        lines = [line for line in done['Audit'].splitlines() if line.startswith(prefix)]
        if len(lines) != 1:
            raise RuntimeError(f'Expected one axiom report for {name}')
        line=lines[0]
        axioms=set(line[len(prefix):].strip('[]').split(', '))
        if not axioms.issubset(allowed): raise RuntimeError(line)
        print(line,flush=True)
    report=[version, 'Project modules built from source with -DautoImplicit=false -DwarningAsError=true.',
            'Dependencies: existing compiled libraries; git revisions matched lake-manifest.json.',
            'No preexisting project oleans in LEAN_PATH.',f'{len(done)} modules passed.',
            f'{len(names)} axiom reports checked.',
            *[f'{m} OK' for m in sorted(done)],'',done['Audit'],'PASS']
    (out/'verification.txt').write_text('\n'.join(report)+'\n',encoding='utf-8')
    (out/'sources.sha256').write_text(''.join(h+'  '+f+'\n' for f,h in inputs.items()),encoding='utf-8')
    print('PASS',flush=True)
if __name__=='__main__': main()
