# Lean verification of the nine-letter generalized-snake root-disk counterexample

The Ehrhart polynomial of the order polytope for `εLRLRLRLRL` has a complex zero $z$ with $|z+13/2|>11/2$. There are nine letters after the initial `ε`. The polynomial is exactly the one defined by the frozen Lean4Human target 8A53. [Frozen target at commit 0187ef3](https://github.com/lean4human/L4H-20261211-220149-8A53-GeneralizedSnakeOrderPolytopeEhrhartPositivity/blob/0187ef3eb957d4a622902d74739670a221ba36da/lean/targets/proposition/Target.lean)

Eon Lee, Andrés R. Vindas-Meléndez and Zhi Wang proposed the disk conjecture in Conjecture 5.1(2). The center is taken on the negative axis specified in that statement, with length counted as in their Definition 2.1. Zijian Zeng previously proved the nine-letter counterexample in Theorem 1.1(1) and Section 4 of his 2026 manuscript, using a rational Rouché certificate. Here the same zero-location failure follows from two exact Schur reductions. [Original paper](https://arxiv.org/pdf/2411.18695v2) · [Zeng's fixed manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/ff1f8cbf2c19cdcc8f8f53630181478bb9acd125/pdfs/BigMac1/BM1-AF03-P13_Exact_counterexamples_to_an_Ehrhart_root_disk_conjecture_for_generalized_snake_posets.pdf) · [DOI](https://doi.org/10.2139/ssrn.7407318)

The final theorem, `alternatingSnake_frozen_has_root_outside`, links the Schur certificate to the frozen order-polytope polynomial. The counting proof reuses the Lean development of Braun and Jal's non-nesting-rook recurrence in the companion 8A91 proof. `PROOF.md` gives the explicit quartic, the Schur reductions and the source comparison. [8A91 proof](https://github.com/lean4human/L4H-20261211-221215-8A91-GeneralizedSnakeEhrhartNumeratorRealNegativeRoots/pull/3) · [Braun and Jal](https://arxiv.org/pdf/2607.00922)

## Replay

The Lean toolchain is `leanprover/lean4:v4.35.0` and the Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Lake lockfile records the full dependency set. With a working Elan installation, run these commands from this directory.

```sh
lake exe cache get
lake env python3 replay.py
python3 verify_counts.py 9
shasum -a 256 -c SHA256SUMS
```

`replay.py` elaborates the exact transitive local import closure in `modules.txt` from source in a single Lean process. It keeps each source file in its own scope and checks the final theorem with `--trust=0` and warnings as errors. Run `lake env python3 replay.py --modules` to build each module separately in an empty temporary directory. It checks that the only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The separate Python check reconstructs the same polynomial by direct weak-label counting and evaluates the integer Schur certificate.
