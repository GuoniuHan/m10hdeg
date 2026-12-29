# The Jacobi continued fraction of a Mahler transform with a multiplier of large degree

**Guo-Niu Han**, December 29, 2026

**Status: draft (December 2026).** The proofs have not yet been fully checked by the
author; this will be done before journal submission. The results and proofs were
first written with the help of the AI assistant Claude (see the section "Use of AI"
of the paper).

## Abstract

Badziahin studied the continued fraction of the Mahler function x^{-1} ∏_{t≥0} P(x^{-d^t})
under the restriction deg P < d, which is essential in his method and in our explicit
algorithms ([m8algo](https://github.com/GuoniuHan/m8algo)) for the Jacobi continued
fraction of the Mahler transform J(x) = P(x) J̄(x^d). We remove this restriction. When
deg P ≥ d, the convergents of J̄, transported by x ↦ x^d, are no longer convergents of J,
but combinations of two consecutive convergents of J with polynomial coefficients α_n,
τ_n; the coefficients of J are then computed block by block by a Euclidean descent that
also updates α_n, τ_n. The normality criterion, and its consequence on irrationality
exponents, extend to all degrees. Modulo a prime p, the automaton method
([m9congr](https://github.com/GuoniuHan/m9congr)) proves normality essentially only when
d is a power of p; for instance, ∏_{t≥0} P(x^{3^t}) is normal, and x^{-1} J(1/x) is badly
approximable, for every P ∈ Z[x] congruent to 1 + x² + x³ modulo 3.

## Files

| file | content |
|---|---|
| [`m10hdeg.pdf`](m10hdeg.pdf) | the paper (24 pages) |
| [`m10hdeg.tex`](m10hdeg.tex) | its LaTeX source (standalone: standard packages, bibliography included) |
| [`f1algo.sage`](f1algo.sage) | reference implementation of the algorithm (Theorem 6) and of the direct J-fraction, used by the checks |
| [`t1_verify.sage`](t1_verify.sage) → [`t1_results.txt`](t1_results.txt) | Proposition 23 (d = e = 2) and its initial values, symbolically; the algorithm against the direct J-fraction |
| [`t2_gen_recurrence.sage`](t2_gen_recurrence.sage) → `t2_recurrence_d<d>_e<e>.txt` | the saved block formulas (Section 8.1) |
| [`t2_check.sage`](t2_check.sage), [`t2_structure.sage`](t2_structure.sage), [`t2_props.sage`](t2_props.sage) → [`t2_results.txt`](t2_results.txt) | the saved formulas; Theorem 9, Corollary 10, Proposition 5, Theorem 16, Theorem 20(a), Remark 21, the Jacobian test (Section 6); Propositions 22, 26, 27 and 28 |
| [`t3_modp_automaton.sage`](t3_modp_automaton.sage) | library: the block map with a state, and Proposition 29 |
| [`t3_scan.sage`](t3_scan.sage), [`t3_scan_frob.sage`](t3_scan_frob.sage), [`t3_scan_late.sage`](t3_scan_late.sage), [`t3_family.sage`](t3_family.sage) | the scans of Section 11 (Table 3), Theorems 1 and 2 with Tables 1 and 2, the characteristic 0 searches |
| [`t3_run_all.sh`](t3_run_all.sh) → [`t3_results.txt`](t3_results.txt) | runs all the `t3_` programs and collects their outputs |

## The programs

**Theorems 1 and 2 are proved by these programs** (Proposition 29: a finite check on an
automaton), and so are the identities of Propositions 23, 26 and 27, which are checked
as identities of rational functions in independent parameters. The other outputs are
numerical tests of proved statements, or the data of Section 11. All computations are
exact, over Q, over F_p or over number fields. The scripts were tested with
SageMath 10.10. Run them from this folder (they load each other and read the
`t2_recurrence_*.txt` files):

```
sage t1_verify.sage                # about 40 s;  output = t1_results.txt
sage t2_check.sage                 # about 25 s   } the three outputs, one after the other,
sage t2_structure.sage             # about 6 min  } form t2_results.txt
sage t2_props.sage                 # about 5 min  }
bash t3_run_all.sh                 # more than 25 minutes on 24 cores; writes t3_results.txt
sage t3_scan.sage 3 3 3            # one scan: d = 3, e = 3, p = 3 (a few seconds)
```

`t3_run_all.sh` starts about sixty jobs in parallel; the longest is the Frobenius case
d = 9 (`sage t3_scan_frob.sage 9 9`).

## License and citation

The programs are released under the MIT License (see [`LICENSE`](LICENSE)). The paper
(`m10hdeg.tex`, `m10hdeg.pdf`) is not covered by this license: © 2026 Guo-Niu Han, all
rights reserved.

If you use the programs, please cite the paper: G.-N. Han, *The Jacobi continued
fraction of a Mahler transform with a multiplier of large degree*, preprint, 2026.
