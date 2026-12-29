#!/bin/bash
# t3_run_all.sh -- regenerates t3_results.txt (task 3).  About 15 minutes on 24 cores.
# Raw outputs go to the temporary folder t3_runs/, which is removed at the end.
H="$(cd "$(dirname "$0")" && pwd)"
R=$H/t3_runs
mkdir -p $R
cd $H
run(){ sage t3_scan.sage "$@" > $R/scan_d$1_e$2_$(echo $3|tr , _|cut -c1-20).txt 2>&1; }
# 1. implementation checks
( sage t3_modp_automaton.sage test; sage t3_modp_automaton.sage crosscheck ) > $R/check.txt 2>&1 &
# 2. scans
run 2 2 2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97 &
for p in 101 103 107 109 113 127 131 137 139 149 151 157 163 167 173 179 181 191 193 197 199; do run 2 2 $p & done
run 2 3 2,3,5,7,11,13,17,19,23,29 & run 2 4 2,3,5,7 & run 2 5 2,3 & run 2 6 2 &
run 3 3 2,3,5,7,11,13,17,19,23,29,31,37,41,43 & run 3 4 2,3,5,7,11,13 & run 3 5 2,3,5 & run 3 6 2,3 & run 3 7 2,3 & run 3 8 3 &
run 4 4 2,3,5,7,11,13,17 & run 4 5 2,3,5 & run 4 6 2,3 & run 4 7 2 &
run 5 4 5 & run 5 5 2,3,5,7 & run 5 6 2,5 & run 6 6 2 & run 6 7 2 & run 8 8 2 & run 9 9 3 &
# 4. Frobenius case, 5. census, 6. qbound
for e in 1 2 3 4 5 6 7 8; do sage t3_scan_frob.sage 3 $e > $R/frob_d3_e$e.txt 2>&1 & done
sage t3_scan_frob.sage 5 5 > $R/frob_d5_e5.txt 2>&1 &
sage t3_scan_frob.sage 5 6 > $R/frob_d5_e6.txt 2>&1 &
sage t3_scan_frob.sage 9 9 > $R/frob_d9_e9.txt 2>&1 &
( sage t3_family.sage census 2 1 1 40 > $R/census_check_d2e1.txt 2>&1; sage t3_family.sage census 3 2 1 30 > $R/census_check_d3e2.txt 2>&1 ) &
( sage t3_family.sage census 2 2 1 40 > $R/census_d2e2_B1.txt 2>&1; sage t3_family.sage census 2 2 2 40 > $R/census_d2e2_B2.txt 2>&1 ) &
sage t3_family.sage census 2 3 1 40 > $R/census_d2e3.txt 2>&1 &
sage t3_family.sage census 3 3 1 30 > $R/census_d3e3.txt 2>&1 &
sage t3_family.sage census 4 4 1 20 > $R/census_d4e4.txt 2>&1 &
( sage t3_family.sage qbound 2 2 4 20000 1000033,998244353 > $R/qbound_d2e2.txt 2>&1; sage t3_family.sage qbound 3 3 2 20000 1000033,998244353 > $R/qbound_d3e3.txt 2>&1 ) &
wait
# 3. late-dying classes (needs the scans)
for f in $R/scan_d2_e2_1*.txt $R/scan_d2_e2_2_*.txt $R/scan_d3_e3_*.txt $R/scan_d4_e4_*.txt; do
  d=$(basename $f | sed 's/scan_d\([0-9]\)_.*/\1/'); sage t3_scan_late.sage $f $d > ${f/scan_/late_} 2>&1 &
done
wait
{
echo "# t3_results.txt -- all outputs of task 3 (highdeg/), produced by t3_run_all.sh."
echo "# Programs: t3_modp_automaton.sage (library; modes test, crosscheck), t3_scan.sage (scans + automaton proofs),"
echo "# t3_scan_frob.sage (Frobenius case d = p, with proved periods), t3_scan_late.sage (death index of late-dying classes),"
echo "# t3_family.sage (modes census, qbound)."
echo "# Conventions: a class (c_1..c_e) mod p means P = 1 + c_1 x + ... + c_e x^e, c_e != 0 mod p; 'orbit' = classes"
echo "# related by x -> zeta x, zeta^{d-1} = 1.  'PROVED' = Proposition verif of t3_modp.tex holds (recurrences never stop)."
echo "# 'a v vanishes before block N' = survives 1000 levels but some v_n = 0 later (exact index in section 3)."
echo; echo "######## 1. implementation checks (sage t3_modp_automaton.sage test; ... crosscheck)"; cat $R/check.txt
echo; echo "######## 2. scans (sage t3_scan.sage d e primes)"
for f in $(ls $R/scan_*.txt | sort -V); do echo "## $(basename $f .txt)"; cat $f; done
echo; echo "######## 3. exact index of the first vanishing v for the late-dying classes (sage t3_scan_late.sage)"
for f in $(ls $R/late_*.txt | sort -V); do echo "## $(basename $f .txt)"; cat $f; done
echo; echo "######## 4. Frobenius case d = p: automata, proved periods (sage t3_scan_frob.sage d e)"
for f in $(ls $R/frob_*.txt | sort -V); do echo "## $(basename $f .txt)"; cat $f; done
echo; echo "######## 5. characteristic 0: census over quadratic fields (sage t3_family.sage census d e B nblocks)"
for f in $R/census_check_d2e1.txt $R/census_check_d3e2.txt $R/census_d2e2_B1.txt $R/census_d2e2_B2.txt $R/census_d2e3.txt $R/census_d3e3.txt $R/census_d4e4.txt; do echo "## $(basename $f .txt)"; cat $f; done
echo; echo "######## 6. over Q: lower bounds for the first vanishing v (sage t3_family.sage qbound d e B N p1,p2)"
cat $R/qbound_d2e2.txt $R/qbound_d3e3.txt
} > $H/t3_results.txt
rm -rf $R
rm -f $H/*.sage.py
echo ALLDONE
