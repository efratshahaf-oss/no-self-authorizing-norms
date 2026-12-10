# No Self-Authorizing Norms: The Diagnostic Closure Theorem

Efrat Lia Shahaf's Lean 4 proofs and Python finite-model checks for the **Diagnostic Closure Theorem** and related results about normative authority, modal non-derivability and framework-level error. The Lean project uses the Lean distribution without Mathlib or other third-party packages. The Python scripts use the standard library.

[Manuscript PDF (revision 204)](https://zenodo.org/records/21660446/preview/Why_Moral_Judgment_Requires_Structural_Pluralism_204.pdf?include_deleted=0) · [Formal companion](docs/formal-companion.docx) · [Software citation](CITATION.cff) · [Author's ORCID](https://orcid.org/0009-0000-5805-7649)

The bundled sources reproduce the author’s Appendix H verification snapshot, including the v154 Lean source comments and the later finite-model checks. `AllAxioms_output.txt` is the recorded Lean 4.34.1 output for that suite.

## Statement and scope

The Diagnostic Closure Theorem shows that, on a transitive frame, diagnostic fixation (`DFIX`) at a configuration rules out framework-level error (`NORMERR`) at every accessible configuration. The formalization distinguishes this persistence result from the explication of judgment: assuming the anchored framework-level error condition, judgment requires a distinct pertaining role whose authority the assessed commitments do not fix. These results hold relative to the stated definitions and hypotheses. Interpreting an actual practice, defending the premise about judgment, and choosing a first-order moral standard require separate arguments.

Version 166 of *No Self-Authorizing Norms: The Diagnostic Closure Theorem* supplies the appendix numbers used below. The author's revision 204 is titled *Why Moral Judgment Requires Structural Pluralism*. Its account of the observing role and moral weighing goes beyond the formal results reproduced here.

## Results and source files

| Concept or result | Published reference | Lean declarations | Finite-model checks |
| --- | --- | --- | --- |
| Framework-level error and verdict-relative fixation | Appendix A, §A.3 | [`DiagnosticClosure.lemma_A_3_1`](DiagnosticClosure.lean), `normerr_iff_not_rfix` | [Core apparatus](verify_core_apparatus.py) |
| Pertaining witness and sole-supplier closure | Appendix A, §E | [`DiagnosticClosure.cor_E_1a`](DiagnosticClosure.lean), `cor_E_1a'` | [Core apparatus](verify_core_apparatus.py) |
| Diagnostic Closure Theorem and its two proof steps | Appendix A, Thm. E.1e | [`DiagnosticClosure.thm_E_1e`](DiagnosticClosure.lean), `lemma_E_1e_a`, `lemma_E_1e_b` | [Core apparatus](verify_core_apparatus.py), [two pertaining roles](verify_nonremovability_and_dual_pertaining.py) |
| Anchored versus neighborhood openness | Appendix A, §D | [`DiagnosticClosure.thm_D_1`](DiagnosticClosure.lean), `prop_D_2` | [Core apparatus](verify_core_apparatus.py) |
| Determination, answerability and anomie | Appendix A, §H | [`Grounded.prop_H_1a`](Grounded.lean), `prop_H_1b`, `reduct_invariant` | — |
| Grounding postulates and non-removability | Appendix A, §I | [`Grounded.prop_I_3`](Grounded.lean), `prop_I_3_nonremovable`, `prop_I_9` | [Non-removability checks](verify_nonremovability_and_dual_pertaining.py) |
| Non-grounding, manifestation and constant-ground closure | Appendix E, §§E.2–E.4 | [`Grounded.cor_E_2_1`](Grounded.lean), `thm_E_3_2`, `cor_I_1c` | [Synthetic-premise factorization](verify_synthetic_premise_factorization.py) |
| Authority-first entitlement and representation | Appendix F, §§4–6 | [`Entitlement.thm_4_1`](Entitlement.lean), `thm_6_1_general`, `thm_6_1` | [Entitlement grounding](verify_entitlement_grounding.py) |
| Canonical defeat and corrigibility | Appendix G, §§5–8 | [`Defeat.thm_5_1`](Defeat.lean), `thm_6_3_core`, `prop_8_1` | [Defeater corrigibility](verify_defeater_corrigibility.py) |
| Operational capacity and conditional AI architecture examples | Appendix B, §§B.1–B.7 and B.10 | — | [Core apparatus](verify_core_apparatus.py), [additional checks](verify_nonremovability_and_dual_pertaining.py) |

The Python checks are deterministic. They include exhaustive sweeps over specified finite domains and seeded samples where indicated in the scripts. The sweeps cover all 171 labeled transitive three-world frames in the reported configuration and 2,097,152 structures in the canonical-defeat sweep. General Lean theorems assert their results for the types and hypotheses in their signatures.

## Reproduce the Lean audit

Install [Elan](https://github.com/leanprover/elan#manual-installation) and [Python 3.12](https://www.python.org/). Run from the repository root. Elan reads [`lean-toolchain`](lean-toolchain) and selects Lean **4.34.1**.

```sh
lake --wfail build
python -X utf8 check_axioms.py
```

Use `python3` or `py -3.12` where that is your Python 3.12 command. `check_axioms.py` runs [`AllAxioms.lean`](AllAxioms.lean), rejects axioms outside `propext`, `Quot.sound` and `Classical.choice`, and compares the resulting 154 declaration reports with the [recorded output](AllAxioms_output.txt), ignoring platform line endings. The baseline records **52** declarations without axioms, **82** using `propext` and/or `Quot.sound` without choice, and **20** using `Classical.choice`. This includes zero dependencies on `sorryAx`.

## Reproduce the finite-model checks

GitHub Actions uses Python **3.12.14**. Run each script in normal mode so assertions are enabled.

```sh
python -X utf8 verify_synthetic_premise_factorization.py
python -X utf8 verify_core_apparatus.py
python -X utf8 verify_nonremovability_and_dual_pertaining.py
python -X utf8 verify_entitlement_grounding.py
python -X utf8 verify_defeater_corrigibility.py
```

[GitHub Actions](.github/workflows/verify.yml) runs the Lean and Python checks on pushes and pull requests and supports manual runs. [`lake-manifest.json`](lake-manifest.json) records an empty third-party dependency list in Lake's manifest format. Inclusion in the Lean package index also depends on [Reservoir's repository eligibility rules](https://reservoir.lean-lang.org/inclusion-criteria).

## Citation and license

Cite this software using [`CITATION.cff`](CITATION.cff) or the [Zenodo DOI for v1.0.0](https://doi.org/10.5281/zenodo.24881249). For other versions, identify the commit or release used. See the [manuscript PDF (revision 204)](https://zenodo.org/records/21660446/preview/Why_Moral_Judgment_Requires_Structural_Pluralism_204.pdf?include_deleted=0) for the philosophical argument and the [formal companion](docs/formal-companion.docx) for the proofs and countermodels. The code is available under the [Apache License, Version 2.0](LICENSE).
