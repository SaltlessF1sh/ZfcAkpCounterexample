# An Accessible Set Functor Converging in $`\kappa + \omega^2`$ Steps in $`\mathrm{ZFC}`$

This repository contains the self-contained mathematical note (`paper/F_Shift_Note_EN.tex` and `paper/F_Shift_Note_EN.pdf`) together with a complete, sorry-free **Lean 4** formalization (`ZfcAkpCounterexample/`) proving that in pure $`\mathrm{ZFC}`$ (with no $`\mathrm{CH}`$, no $`\mathrm{GCH}`$, and no large cardinals), there exists an injection-preserving $`(2^{\aleph_0})^{++}`$-accessible set endofunctor $`F : \mathbf{Set} \to \mathbf{Set}`$ whose terminal sequence stabilizes at precisely

```math
\mathrm{Mon}(F) = \mathrm{Stab}(F) = \kappa + \omega^2 \notin \mathcal{S}_{\mathrm{AKP}}, \qquad \mu_{\mathrm{fin}}(F) = \kappa,
```

where

```math
\theta := 2^{\aleph_0}, \qquad \kappa := \min\bigl\{\lambda \in \mathbf{Card} \;\big|\; 2^\lambda > \theta\bigr\} \in \mathbf{Reg}, \qquad h := \theta^+,
```

and

```math
\mathcal{S}_{\mathrm{AKP}} := \{0, 1\} \cup \mathbf{Reg} \cup \bigl\{\alpha + \beta \;\big|\; \alpha, \beta \in \mathbf{Reg},\; \beta \le \alpha\bigr\}.
```

Under $`\mathrm{ZFC} + \mathrm{CH}`$, this specializes immediately to an $`\omega_3`$-accessible functor stabilizing at $`\omega_1 + \omega^2 \notin \mathcal{S}_{\mathrm{AKP}}`$.

---

## Repository Contents

- **`paper/`**
  - [`paper/F_Shift_Note_EN.tex`](paper/F_Shift_Note_EN.tex) — LaTeX source of the 7-page note.
  - [`paper/F_Shift_Note_EN.pdf`](paper/F_Shift_Note_EN.pdf) — compiled PDF.
- **`ZfcAkpCounterexample/`** — Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) formalization (13 modules, **0 `sorry`**, **only standard axioms** `propext`, `Classical.choice`, `Quot.sound`).

---

## Paper-to-Lean Cross-Reference

| Paper Reference | Mathematical Content | Lean 4 Module & Key Declarations |
| :--- | :--- | :--- |
| **Proposition 1.1** | Bukovský's jump cardinal $`\kappa \in \mathbf{Reg}`$, $`\aleph_1 \le \kappa \le \theta`$, $`\theta^{<\kappa} = \theta`$, $`h \le 2^\kappa`$ | [`Jump/Cardinal.lean`](ZfcAkpCounterexample/Jump/Cardinal.lean): `kappa`, `kappa_isRegular`, `theta_pow_le_theta_of_lt_kappa`, `hCard_le_two_pow_kappa` |
| **Definition 1.2** | $`F = G \sqcup K`$ ($`G = \mathcal{P}_{<\kappa}`$, $`K(X) = \{(E_n) \mid \lvert E_n \rvert = h\} / {\equiv_{\mathrm{fin}}}`$), natural $`\iota : G \Rightarrow F`$, $`d : F \Rightarrow G`$ | [`Shift/Def.lean`](ZfcAkpCounterexample/Shift/Def.lean): `FShift`, `inclG`, `retractG`, `inclChain`, `retractChain` |
| **Notation** | Terminal sequence $`(A_\alpha, f_\alpha^\beta)`$, $`\mathrm{Mon}(F)`$, $`\mathrm{Stab}(F)`$, $`\mu_{\mathrm{fin}}(F)`$, $`\mathcal{S}_{\mathrm{AKP}}`$ | [`Abstract/SetFunctor.lean`](ZfcAkpCounterexample/Abstract/SetFunctor.lean), [`Abstract/FinalSequence.lean`](ZfcAkpCounterexample/Abstract/FinalSequence.lean), [`Abstract/Stabilization.lean`](ZfcAkpCounterexample/Abstract/Stabilization.lean), [`Abstract/CoalgebraObs.lean`](ZfcAkpCounterexample/Abstract/CoalgebraObs.lean) |
| **Proposition 1.3** | $`F`$ is a covariant endofunctor, preserves all injections, and lies in $`\mathbf{Acc}_{h^+}(\mathbf{Set})`$ | [`Shift/Def.lean`](ZfcAkpCounterexample/Shift/Def.lean): `FShift`; [`Shift/Local.lean`](ZfcAkpCounterexample/Shift/Local.lean): `FShift_preserves_injective`, `FShift_isAccessible` |
| **Lemma 2.1** | $`\forall \alpha < \kappa,\; \lvert A_\alpha^G \rvert \le \theta < h`$; $`\iota_\alpha : A_\alpha^G \xrightarrow{\sim} A_\alpha`$ ($`\alpha \le \kappa`$) | [`Base/Chain.lean`](ZfcAkpCounterexample/Base/Chain.lean): `card_stage_boundedP_le_theta`; [`Shift/Def.lean`](ZfcAkpCounterexample/Shift/Def.lean): `inclChain_bijective_of_le_kappaOrd` |
| **Proposition 2.2** | Base functor $`G = \mathcal{P}_{<\kappa}`$: $`\mu_{\mathrm{fin}}(G) = \mathrm{Mon}(G) = \kappa`$, $`\lvert A_\kappa^G \rvert = 2^\kappa \ge h`$, $`\mathrm{Stab}(G) = \kappa + \omega`$ (Lean proves the needed one-sided bounds: $`\mu_{\mathrm{fin}}(G), \mathrm{Mon}(G) \le \kappa`$, $`\lvert A_\kappa^G \rvert \ge 2^\kappa \ge h`$, $`\mathrm{Stab}(G) \le \kappa + \omega`$) | [`Base/BoundedP.lean`](ZfcAkpCounterexample/Base/BoundedP.lean), [`Base/Chain.lean`](ZfcAkpCounterexample/Base/Chain.lean): `boundedP_tail_monic`, `obs_boundedP_final_kappaOrd_injective`, `two_pow_kappa_le_card_stage_boundedP_kappaOrd`, `hCard_le_card_stage_boundedP_kappaOrd`, `boundedP_stabilizesAt_kappaOrd_add_omega`, `boundedP_final` |
| **Lemma 2.3** | $`\lvert C \rvert = \lvert \Omega_G \rvert \le \theta < h`$ via pointed $`< \kappa`$-subcoalgebra coding | [`Base/SmallCodes.lean`](ZfcAkpCounterexample/Base/SmallCodes.lean): `card_boundedP_final_le_theta`, `card_boundedP_final_lt_hCard` |
| **Lemma 3.1** | Rigid core subchain $`C_\xi = c_\xi[C] \subseteq A_\xi`$ ($`\xi \ge \kappa`$) | [`Shift/Image.lean`](ZfcAkpCounterexample/Shift/Image.lean): `embC`, `f_embC`, `embC_injective`, `succEquiv_embC`, `card_range_embC_lt_hCard` |
| **Lemma 3.2** | Moving small-image estimate $`f_{\kappa + \beta}^{\kappa + \omega + \beta}[A_{\kappa + \omega + \beta}] = C_{\kappa + \beta}`$ | [`Shift/Image.lean`](ZfcAkpCounterexample/Shift/Image.lean): `moving_small_image`, `moving_small_image_eq` |
| **Corollary 3.3** | $`\mathrm{Stab}(F) \le \kappa + \omega^2`$, $`\Omega_F \cong (C, \mathsf{L} \circ \omega_G)`$, $`\mu_{\mathrm{fin}}(F) = \kappa`$ | [`Shift/Image.lean`](ZfcAkpCounterexample/Shift/Image.lean): `FShift_stabilizesAt_top`, `FShift_final`, `FShift_muFin` |
| **Lemma 4.1 & Corollary 4.2** | Singleton right-shift operators $`w_k`$, shift law, prefix collapse, and limit injectivity | [`Shift/Image.lean`](ZfcAkpCounterexample/Shift/Image.lean): `wrap`, `f_wrap`, `f_wrap_lt`, `proj_wrap_injective`, `f_wrap_mid`, `proj_wrap_mid_injective` |
| **Lemma 4.3** | Block cardinality regeneration: $`\forall j < \omega,\; \lvert A_{\lambda_j} \rvert \ge h`$ | [`Shift/Blocks.lean`](ZfcAkpCounterexample/Shift/Blocks.lean): `card_stage_FShift_block_ge_hCard` |
| **Lemma 4.4** | Cofinal non-injectivity: $`\forall j < \omega,\; f_{\lambda_{j+1}}^{\lambda_{j+1}+1}`$ is not injective (via Lemma 3.2 at $`\beta = \omega \cdot j + m`$) | [`Shift/Blocks.lean`](ZfcAkpCounterexample/Shift/Blocks.lean): `not_injective_step_block` |
| **Theorem 5.1 & $`\mathrm{CH}`$ Specialization** | Pure-$`\mathrm{ZFC}`$ stabilization at $`\kappa + \omega^2 \notin \mathcal{S}_{\mathrm{AKP}}`$ and $`\mathrm{CH}`$ specialization to $`\omega_1 + \omega^2 \in \mathbf{Acc}_{\omega_3}(\mathbf{Set})`$ | [`Main.lean`](ZfcAkpCounterexample/Main.lean): `topOrd_not_in_AKP`, `pure_zfc_refutation_of_general_AKP`, `omega1_add_omega_sq_in_Acc_omega3_of_CH` |
| **Additional Lean-verified properties** *(not stated in the note)* | $`F`$ is not finitely blind and does not preserve weak pullbacks | [`Shift/Local.lean`](ZfcAkpCounterexample/Shift/Local.lean): `FShift_not_finitely_blind`, `FShift_not_preservesWeakPullbacks` |

---

## Building and Verifying

### Lean 4 Formalization

Requires Lean 4 (`elan` will automatically select `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get
lake build
```

To verify that both main theorems depend exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import ZfcAkpCounterexample
#print axioms ZfcAkpCounterexample.pure_zfc_refutation_of_general_AKP
#print axioms ZfcAkpCounterexample.omega1_add_omega_sq_in_Acc_omega3_of_CH
EOF
```

### LaTeX Note

```bash
cd paper
pdflatex F_Shift_Note_EN.tex
pdflatex F_Shift_Note_EN.tex
```

---

## AI Assistance & Formal Verification Note

Large language models / AI assistants were actively used throughout this project—including exploring the counterexample construction, drafting and refining intermediate proof steps, editing the LaTeX exposition, and writing the Lean 4 formalization.

To ensure mathematical soundness independently of AI-assisted drafting, every definition and theorem in the main result (Theorem 5.1 and its $`\mathrm{CH}`$ specialization) has been formally verified by the Lean 4 kernel (`v4.36.0`) with zero `sorry`s and relying exclusively on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The reader can audit the exact formalized definitions directly in `ZfcAkpCounterexample/Abstract/` and `ZfcAkpCounterexample/Shift/Def.lean` and reproduce the kernel check using the commands above.

---

## License

MIT License — see [`LICENSE`](LICENSE).
