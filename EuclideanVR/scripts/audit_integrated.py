"""Fail closed on missing declarations or unexpected foundational dependencies."""
import pathlib,re,sys
root=pathlib.Path(__file__).resolve().parents[1]
expected=set(re.findall(r'^#print axioms (\S+)$',(root/'AxiomAudit.lean').read_text(),re.M))
assert len(expected)==105, expected
log=pathlib.Path(sys.argv[1]).read_text()
allowed={'propext','Classical.choice','Quot.sound'}
seen=set()
for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    assert {x.strip() for x in deps.split(',') if x.strip()} <= allowed,(name,deps)
    seen.add(name)
seen.update(re.findall(r"'([^']+)' does not depend on any axioms",log))
assert expected <= seen, sorted(expected-seen)
assert not re.search(r'\bsorryAx\b|error:',log)
print(f'PASS: {len(expected)} expected declarations audited; standard foundations only.')
