# t3_scan_late.sage -- for the classes of a scan output which survive 1000 levels but die later
# ("a v vanishes before block ..."), the exact index of the first vanishing v:
#   sage t3_scan_late.sage <scan output file> d
load('t3_modp_automaton.sage')
import sys, re, ast
fn=sys.argv[1]; d=int(sys.argv[2]); p=None
for ln in open(fn):
    m=re.match(r'd=\d+ e=\d+ p=(\d+):',ln)
    if m: p=int(m.group(1)); continue
    if 'vanishes before' in ln:
        orb=ast.literal_eval(ln.split(':')[0].replace('orbit','').strip())
        z=first_zero(GF(p),d,list(orb[0]),70000)
        print("p=%d orbit %s : first vanishing v_%d"%(p,orb,z)); sys.stdout.flush()
