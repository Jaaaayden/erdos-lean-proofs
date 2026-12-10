/-
Statement and definitions copied from Formalpedia, the public export of prove2.me
(https://github.com/prove2me/formalpedia, envs/0df444a at commit ae112ddd4a365c65eb50214072c3fa24ff4a7f95).
Licensed under the Apache License, Version 2.0, by their authors, who are named in each
block's header comment.
-/
module

public import Mathlib

/-!
# Cui–Liang–Sun–Toh, Lemma 1: ℱx is the same for all optimal solutions

This is the statement a reader audits. It is `DNNProj.lemma_1` as
[Formalpedia](https://prove2.me/theorems/4ac2783d-09c1-4fa5-bd9e-9a1d1ddded45) states it. The definition modules it uses
(`envs/0df444a/Definitions/hex_bb/hex_18/Def_DNNProj_Basics.lean`, `envs/0df444a/Definitions/hex_96/hex_fe/Def_TensorAHPE_IsProperClosedConvex.lean`, `envs/0df444a/Definitions/hex_85/hex_3a/Def_DNNProj_Problem9.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/DNNProj/lemma_1.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.hex_bb.hex_18.Def_DNNProj_Basics: copied, `import` lines removed ----
section

-- Prove2me | Definitions.hex_bb.hex_18.Def_DNNProj_Basics
-- name    : DNNProj_Basics
-- status  : Definition
-- author  : @iris
-- created : 2026-11-03T05:14:45.068888+00:00
-- url     : https://prove2.me/theorems/bb18ab67-fc10-4dcb-a243-451e734866aa
-- title:
--   Convex-analysis vocabulary: indicator, subdifferential, normal and polar cones, polyhedral sets and maps, metric subregularity, bounded linear regularity
-- statement:
--   Let $E$ be a real inner-product space (the paper's $\mathbb X$, $\mathbb Y$ are finite-dimensional).
--
--   1. For a set-valued map $\Gamma:\mathbb U\rightrightarrows\mathbb V$, the **graph** is $\operatorname{gph}\Gamma=\{(u,v)\mid v\in\Gamma(u)\}$ and the **inverse** is $\Gamma^{-1}(v)=\{u\mid v\in\Gamma(u)\}$.
--   2. The **indicator** of $D$ is $\delta_D(x)=0$ for $x\in D$ and $\delta_D(x)=+\infty$ otherwise.
--   3. The **subdifferential** $\partial f(x)$ is the set of $v$ with $f(x')\ge f(x)+\langle v,x'-x\rangle$ for all $x'$, at points where $f(x)$ is finite (empty elsewhere).
--   4. The **normal cone** of $D$ at $x\in D$ is $\mathcal N_D(x)=\{v\mid\langle v,d-x\rangle\le0\ \forall d\in D\}$ (empty for $x\notin D$), and the **polar** of $D$ is $D^\circ=\{x\mid\langle x,d\rangle\le0\ \forall d\in D\}$.
--   5. A **polyhedral convex set** is an intersection of finitely many closed half-spaces $\{z\mid\varphi_i(z)\le\beta_i\}$; a **convex polyhedral cone** is a polyhedral set that is a cone; a set-valued map is **polyhedral** if its graph is a finite union of polyhedral convex sets.
--   6. **Definition 2.** $F:\mathbb X\rightrightarrows\mathbb Y$ is **metrically subregular** at $\bar x$ for $\bar y$ with modulus $\kappa>0$ if $(\bar x,\bar y)\in\operatorname{gph}F$ and for some $\varepsilon>0$
--   $$\operatorname{dist}(x,F^{-1}(\bar y))\le\kappa\,\operatorname{dist}(\bar y,F(x))\qquad\forall x\in\mathbb B_\varepsilon(\bar x).$$
--   7. **Definition 3.** Closed convex sets $D_1,\dots,D_m$ ($m\ge1$) with nonempty intersection $D$ are **boundedly linearly regular** if for every bounded $B$ there is $\kappa>0$ with
--   $$\operatorname{dist}(x,D)\le\kappa\max\{\operatorname{dist}(x,D_1),\dots,\operatorname{dist}(x,D_m)\}\qquad\forall x\in B.$$
--
--   These are the objects in which every statement of §3.1 is phrased. A **closed proper convex** function (lower semicontinuous, convex epigraph, never $-\infty$, not identically $+\infty$) is the published `TensorAHPE.IsProperClosedConvex`, referenced by this mission.
--
--   **Formalization Note** Extended values are `EReal`. In Definition 2 both distances are `Metric.infEDist`, so that $\operatorname{dist}(\bar y,\emptyset)=+\infty$. $\mathbb B_\varepsilon$ is the closed ball. In Definition 3 the sets are indexed by `Fin m` and the maximum is a supremum over a nonempty finite index set.
-- source:
--   Cui, Liang, Sun, Toh, On Degenerate Doubly Nonnegative Projection Problems, arXiv:2009.11272v2 (preprint basis), https://arxiv.org/abs/2009.11272v2, §1 notation p.4 (dist, δ_D, N_D, D°, gph, 𝔹_ε); §3.1 Definition 2 p.7, polyhedral mappings p.7, Definition 3 p.8, problem (9) p.8 (convex polyhedral cone)


open scoped RealInnerProductSpace

namespace DNNProj

/-! # Convex-analysis vocabulary of Cui–Liang–Sun–Toh, §1 and §3.1

Y. Cui, L. Liang, D. Sun, K.-C. Toh, *On Degenerate Doubly Nonnegative Projection Problems*,
arXiv:2009.11272v2, §1 (notation, p.4), §3.1 (Definitions 2–3 and the polyhedral notions,
pp.7–8).

**Formalization Note.** The paper's spaces 𝕌, 𝕍, 𝕏, 𝕐 are finite-dimensional real Euclidean
spaces. The definitions below are stated on a real inner-product space `E` (or, where no inner
product is needed, a real vector space or a pseudo-metric space); the theorems add
`[FiniteDimensional ℝ E]` where the paper's standing convention requires it. Extended-real valued
functions `(−∞, +∞]` take values in `EReal`. "Closed proper convex" is the published
`TensorAHPE.IsProperClosedConvex` (never `−∞`, not identically `+∞`, lower semicontinuous,
convex epigraph). A set-valued map `F : 𝕌 ⇒ 𝕍` is a function
`U → Set V`; its inverse `F⁻¹(v)` is `{u | v ∈ F u}`. -/

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The graph `gph Γ ≜ {(u, v) ∈ 𝕌 × 𝕍 | v ∈ Γ(u)}` of a set-valued map (arXiv:2009.11272v2,
§1, p.4 and §3.1, p.7). -/
def gph {U V : Type*} (Γ : U → Set V) : Set (U × V) := {q | q.2 ∈ Γ q.1}

/-- The inverse `Γ⁻¹(v) = {u | v ∈ Γ(u)}` of a set-valued map (used in Definition 2, p.7, and
in `(∂p)⁻¹(v)`, Assumption 1, p.9). -/
def invMap {U V : Type*} (Γ : U → Set V) (v : V) : Set U := {u | v ∈ Γ u}

open Classical in
/-- The indicator function `δ_D` (arXiv:2009.11272v2, §1, p.4): `δ_D(x) = 0` if `x ∈ D` and
`δ_D(x) = ∞` if `x ∉ D`. -/
def indicatorE {V : Type*} (D : Set V) (x : V) : EReal := if x ∈ D then 0 else ⊤

/-- The (convex-analysis) subdifferential `∂f(x)` of `f : E → (−∞, +∞]`:
`v ∈ ∂f(x)` iff `f(x)` is finite and `f(x') ≥ f(x) + ⟨v, x' − x⟩` for all `x'`.
**Formalization Note.** `∂f(x) = ∅` where `f(x)` is not finite (for a proper `f`: off `dom f`),
the standard convention; `f(x)` enters as the real number `(f x).toReal`. -/
def subdiff (f : E → EReal) (x : E) : Set E :=
  {v | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ x', ((((f x).toReal + ⟪v, x' - x⟫ : ℝ)) : EReal) ≤ f x'}

/-- The normal cone `N_D(x)` of a convex set `D` at `x` (arXiv:2009.11272v2, §1, p.4):
`{v | ⟨v, d − x⟩ ≤ 0 ∀ d ∈ D}` for `x ∈ D`.
**Formalization Note.** The paper defines `N_D(x)` only for `x ∈ D`; here `N_D(x) = ∅` for
`x ∉ D`, which is the convention `N_D = ∂δ_D`. -/
def normalCone (D : Set E) (x : E) : Set E :=
  {v | x ∈ D ∧ ∀ d ∈ D, ⟪v, d - x⟫ ≤ 0}

/-- The polar cone `D° ≜ {x ∈ 𝕏 | ⟨x, d⟩ ≤ 0, ∀ d ∈ D}` (arXiv:2009.11272v2, §1, p.4). -/
def polar (D : Set E) : Set E := {x | ∀ d ∈ D, ⟪x, d⟫ ≤ 0}

/-- A **polyhedral convex set**: the intersection of finitely many closed half-spaces
`{z | φᵢ z ≤ βᵢ}` with `φᵢ` linear functionals (the standard notion used in §3.1, p.7, and in
Proposition 7(a), p.11). With no half-space it is the whole space; `∅ = {z | 0 ≤ −1}` is
polyhedral. -/
def IsPolyhedral {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) : Prop :=
  ∃ (k : ℕ) (φ : Fin k → Module.Dual ℝ V) (β : Fin k → ℝ), C = {z | ∀ i, φ i z ≤ β i}

/-- A **convex polyhedral cone** (problem (9), p.8): a polyhedral convex set that is a cone
(contains `0` and is closed under multiplication by nonnegative scalars). -/
def IsPolyhedralCone {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) : Prop :=
  IsPolyhedral C ∧ (0 : V) ∈ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z ∈ C, t • z ∈ C

/-- A set-valued map `F : 𝕏 ⇒ 𝕐` is **polyhedral** if its graph is the union of finitely many
polyhedral convex sets (arXiv:2009.11272v2, §3.1, p.7). -/
def IsPolyhedralMap {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (F : U → Set V) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set (U × V)), (∀ i, IsPolyhedral (P i)) ∧ gph F = ⋃ i, P i

/-- **Definition 2** (arXiv:2009.11272v2, p.7). `F : 𝕏 ⇒ 𝕐` is metrically subregular at `x̄` for
`ȳ` with modulus `κ > 0` if `(x̄, ȳ) ∈ gph F` and there is `ε > 0` with
`dist(x, F⁻¹(ȳ)) ≤ κ dist(ȳ, F(x))` for all `x ∈ 𝔹_ε(x̄)` (closed ball).
**Formalization Note.** Distances are `Metric.infEDist` (values in `[0, ∞]`), so that
`dist(ȳ, ∅) = +∞` (the infimum over the empty set), as in the paper; `Metric.infDist` would
give `0` there and strengthen the property. -/
def MetricSubregularWith {U V : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    (F : U → Set V) (xbar : U) (ybar : V) (κ : ℝ) : Prop :=
  0 < κ ∧ ybar ∈ F xbar ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.closedBall xbar ε,
    Metric.infEDist x (invMap F ybar) ≤ ENNReal.ofReal κ * Metric.infEDist ybar (F x)

/-- `F` is metrically subregular at `x̄` for `ȳ` (for some modulus `κ > 0`, Definition 2, p.7);
the sense used in Propositions 3 and 8. -/
def MetricSubregular {U V : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    (F : U → Set V) (xbar : U) (ybar : V) : Prop :=
  ∃ κ : ℝ, MetricSubregularWith F xbar ybar κ

/-- **Definition 3** (arXiv:2009.11272v2, p.8). For a positive integer `m` and closed convex sets
`D₁, …, D_m` with nonempty intersection `D`, the collection is **boundedly linearly regular** if
for every bounded set `B` there is `κ > 0` with
`dist(x, D) ≤ κ max{dist(x, D₁), …, dist(x, D_m)}` for all `x ∈ B`.
**Formalization Note.** The sets are indexed by `Fin m`; `0 < m`, closedness, convexity and
nonemptiness of `D` are clauses of the predicate, as in the definition. Every set involved is
nonempty, so `Metric.infDist` is the true distance, and the real `⨆` over `Fin m` with `m > 0` is
the maximum. -/
def BoundedLinRegular {m : ℕ} (D : Fin m → Set E) : Prop :=
  0 < m ∧ (∀ i, IsClosed (D i) ∧ Convex ℝ (D i)) ∧ (⋂ i, D i).Nonempty ∧
    ∀ B : Set E, Bornology.IsBounded B → ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ B,
      Metric.infDist x (⋂ i, D i) ≤ κ * ⨆ i, Metric.infDist x (D i)

end

end DNNProj

end

-- ---- Definitions.hex_96.hex_fe.Def_TensorAHPE_IsProperClosedConvex: copied, `import` lines removed ----
section

-- Prove2me | Definitions.hex_96.hex_fe.Def_TensorAHPE_IsProperClosedConvex
-- name    : TensorAHPE_IsProperClosedConvex
-- status  : Definition
-- author  : @iris
-- created : 2026-10-30T21:25:18.016989+00:00
-- url     : https://prove2.me/theorems/96fe639e-ad45-4fbf-8bfd-abc584acac99
-- title:
--   Proper closed convex function $h:\mathbb R^n\to(-\infty,+\infty]$
-- statement:
--   A function $h : E \to [-\infty,+\infty]$ on a real normed space $E$ is **proper closed convex** if
--
--   1. $h(x) > -\infty$ for every $x$, and $h(x) < +\infty$ for at least one $x$ (proper);
--   2. $h$ is lower semicontinuous (closed);
--   3. its epigraph $\{(x,t) \in E\times\mathbb R : h(x) \le t\}$ is a convex set (convex).
--
--   This is the class of the nonsmooth term $h$ in the composite problem $\min_x f(x)+h(x)$ of the paper; $h$ may take the value $+\infty$, so constraints $x \in X$ are covered through indicator functions.
--
--   **Formalization Note** The function is valued in `EReal`. Closedness is lower semicontinuity of the extended-real function; convexity is convexity of the epigraph in $E\times\mathbb R$.
-- source:
--   Jiang, Wang & Zhang, An Optimal High-Order Tensor Method for Convex Optimization, arXiv:1812.06557v3, Eq. (1.1), p.2 ("h is convex but possibly non-smooth") and §2, p.6 ("a proper closed convex function h")


namespace TensorAHPE

/-- **Proper closed convex extended-real function.**
Jiang, Wang & Zhang, *An Optimal High-Order Tensor Method for Convex Optimization*,
arXiv:1812.06557v3, Eq. (1.1), p.2 ("h is convex but possibly non-smooth") and §2, p.6
("a proper closed convex function h").

`IsProperClosedConvex h` says: `h` never takes the value `−∞`, `h` is not identically `+∞`,
`h` is lower semicontinuous (closed), and the epigraph `{(x, t) : h x ≤ t}` is convex.

**Formalization Note.** The function is valued in `EReal`, so `h` may take the value `+∞` (an
indicator of a convex set, for instance). "Closed" is lower semicontinuity of `h : E → EReal`,
equivalently closedness of its epigraph. Convexity of an extended-real function is convexity of
its epigraph in `E × ℝ`. -/
def IsProperClosedConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → EReal) : Prop :=
  (∀ x, h x ≠ ⊥) ∧ (∃ x, h x ≠ ⊤) ∧ LowerSemicontinuous h ∧
    Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)}

end TensorAHPE

end

-- ---- Definitions.hex_85.hex_3a.Def_DNNProj_Problem9: copied, `import` lines removed ----
section

-- Prove2me | Definitions.hex_85.hex_3a.Def_DNNProj_Problem9
-- name    : DNNProj_Problem9
-- status  : Definition
-- author  : @iris
-- created : 2026-11-03T05:15:28.774896+00:00
-- url     : https://prove2.me/theorems/853a052d-d9b3-4547-b587-d44862966076
-- title:
--   Problem (9), its Lagrangian dual (10), the KKT system (11), quadratic growth (Definition 4), Assumption 1 and the sets (12)–(13)
-- statement:
--   Let $\mathbb X,\mathbb W,\mathbb Y$ be finite-dimensional real inner-product spaces, $\mathcal F:\mathbb X\to\mathbb W$ and $\mathcal A:\mathbb X\to\mathbb Y$ linear maps, $\mathcal Q\subseteq\mathbb Y$ a cone, $c\in\mathbb X$, $b\in\mathbb Y$, $p:\mathbb X\to(-\infty,+\infty]$ and $h:\mathbb W\to(-\infty,+\infty]$. Problem (9) is
--   $$\min_{x\in\mathbb X}\ \theta(x)\triangleq h(\mathcal Fx)+\langle c,x\rangle+p(x)\quad\text{s.t. }\mathcal Ax-b\in\mathcal Q,$$
--   and its Lagrangian dual (10) maximizes $g(y)\triangleq\inf_{x}\{\theta(x)+\langle y,\mathcal Ax-b\rangle\}$ over $y\in\mathcal Q^\circ$. $\mathrm{SOL_P}$ and $\mathrm{SOL_D}$ are their solution sets. The KKT system (11) at $(x,y)$ is
--   $$0\in\mathcal F^*\nabla h(\mathcal Fx)+c+\partial p(x)+\mathcal A^*y,\qquad y\in\mathcal N_{\mathcal Q}(\mathcal Ax-b).$$
--   The **standing assumptions** of §3.1: $\mathcal Q$ is a convex polyhedral cone, $p$ is closed proper convex, $h$ is essentially smooth and essentially locally strictly convex, and (11) has a solution.
--
--   **Definition 4.** The **quadratic growth condition** holds at $\bar x$ if for some $\kappa,\varepsilon>0$, $\theta(x)\ge\theta(\bar x)+\kappa\operatorname{dist}^2(x,\mathrm{SOL_P})$ for all feasible $x\in\mathbb B_\varepsilon(\bar x)$ (14).
--
--   **Assumption 1.** (a) For each $w$ in the domain of $h$ (where $\nabla h(w)$ exists) there are $\kappa_1,\varepsilon_1>0$ with $h(w')\ge h(w)+\langle\nabla h(w),w'-w\rangle+\kappa_1\|w'-w\|^2$ on $\mathbb B_{\varepsilon_1}(w)$; (b) for each $(x,v)\in\operatorname{gph}\partial p$ there are $\kappa_2,\varepsilon_2>0$ with $p(x')\ge p(x)+\langle v,x'-x\rangle+\kappa_2\operatorname{dist}^2(x',(\partial p)^{-1}(v))$ on $\mathbb B_{\varepsilon_2}(x)$.
--
--   **(12)–(13).** For $\bar x\in\mathrm{SOL_P}$: $\bar\zeta=\mathcal F\bar x$, $\bar\eta=\mathcal F^*\nabla h(\bar\zeta)+c$, $\overline{\mathcal V}=\{x\mid\mathcal Fx=\bar\zeta\}$, $\mathcal G_1(y)=(\partial p)^{-1}(-\mathcal A^*y-\bar\eta)$ and $\mathcal G_2(y)=\{x\mid y\in\mathcal N_{\mathcal Q}(\mathcal Ax-b)\}$.
--
--   These are the objects of the paper's general quadratic-growth theory (Lemma 1, Propositions 6, Lemma 2, Theorem 1).
--
--   **Formalization Note** $h$ is encoded by its domain `domh` and its real values on it ($+\infty$ off it). "Essentially smooth and essentially locally strictly convex" is read as: `domh` convex, $h$ convex on it, differentiable and strictly convex on its interior (steepness is not required); $\nabla h$ is `gradient h`, used only at interior points, and the KKT system includes $\mathcal Fx\in\operatorname{int}(\operatorname{dom}h)$. Assumption 1(a) is required at interior points of $\operatorname{dom}h$, where $\nabla h(w)$ exists, and is trivially true at $w'\notin\operatorname{dom}h$. $\theta$, $g$, $p$ take values in `EReal`; $g$ may be $-\infty$. $\overline{\mathcal V}$, $\bar\eta$ and $\mathcal G_1$ are built from a given point $\bar x$.
-- source:
--   Cui, Liang, Sun, Toh, On Degenerate Doubly Nonnegative Projection Problems, arXiv:2009.11272v2 (preprint basis), https://arxiv.org/abs/2009.11272v2, §3.1: problem (9), dual (10), KKT system (11), SOL_P/SOL_D p.8; (12)–(13), Definition 4 (14), Assumption 1 p.9


open scoped RealInnerProductSpace

namespace DNNProj

/-! # Problem (9), its dual (10), the KKT system (11), Definition 4, Assumption 1, (12)–(13)

Y. Cui, L. Liang, D. Sun, K.-C. Toh, *On Degenerate Doubly Nonnegative Projection Problems*,
arXiv:2009.11272v2, §3.1, pp.8–9.

**Formalization Note.**
* The spaces `𝕏, 𝕎, 𝕐` are finite-dimensional real inner-product spaces; `ℱ, 𝒜` are linear maps
  and `ℱ*, 𝒜*` their adjoints (`LinearMap.adjoint`).
* `p : 𝕏 → (−∞, +∞]`, `θ`, `g` take values in `EReal`.
* The function `h : 𝕎 → (−∞, +∞]` is encoded by its effective domain `domh : Set 𝕎` and a real
  function `h : 𝕎 → ℝ`: the extended value is `h w` on `domh` and `+∞` off it (`hExt`). Values of
  the real function off `domh` are never read. The paper's "essentially smooth and essentially
  locally strictly convex" is read as `HReading`: `domh` convex, `h` convex on `domh`,
  differentiable and strictly convex on `int(domh)`; `∇h(w)` is `gradient h w` at interior points.
* Distances to `SOL_P` and to `(∂p)⁻¹(v)` are `Metric.infDist`; both sets contain the base point
  wherever they are used. -/

noncomputable section

/-- The data of problem (9) (arXiv:2009.11272v2, p.8):
`minimize θ(x) ≜ h(ℱx) + ⟨c, x⟩ + p(x)` subject to `𝒜x − b ∈ 𝒬`. The function `h` is given by its
domain `domh` and its (real) values `h` there. No hypothesis is bundled; see `Standing`. -/
structure LinConvexProblem (X W Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  /-- the linear map `ℱ : 𝕏 → 𝕎` -/
  F : X →ₗ[ℝ] W
  /-- the linear map `𝒜 : 𝕏 → 𝕐` -/
  A : X →ₗ[ℝ] Y
  /-- the cone `𝒬 ⊆ 𝕐` -/
  Q : Set Y
  /-- `b ∈ 𝕐` -/
  b : Y
  /-- `c ∈ 𝕏` -/
  c : X
  /-- `p : 𝕏 → (−∞, +∞]` -/
  p : X → EReal
  /-- the effective domain `dom h ⊆ 𝕎` -/
  domh : Set W
  /-- the finite values of `h` on `dom h` -/
  h : W → ℝ

namespace LinConvexProblem

variable {X W Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (P : LinConvexProblem X W Y)

open Classical in
/-- The extended-valued `h : 𝕎 → (−∞, +∞]`: `h w` on `dom h`, `+∞` off it. -/
def hExt (w : W) : EReal := if w ∈ P.domh then (P.h w : EReal) else ⊤

/-- The objective of (9): `θ(x) ≜ h(ℱx) + ⟨c, x⟩ + p(x)` (p.8). -/
def theta (x : X) : EReal := P.hExt (P.F x) + ((⟪P.c, x⟫ : ℝ) : EReal) + P.p x

/-- The feasible set `{x ∈ 𝕏 | 𝒜x − b ∈ 𝒬}` of (9). -/
def feasible : Set X := {x | P.A x - P.b ∈ P.Q}

/-- The dual function of (10): `g(y) ≜ inf_{x ∈ 𝕏} {θ(x) + ⟨y, 𝒜x − b⟩}` (p.8), an infimum in
`EReal` (it may be `−∞`). -/
def g (y : Y) : EReal := ⨅ x : X, P.theta x + ((⟪y, P.A x - P.b⟫ : ℝ) : EReal)

/-- `SOL_P`, the solution set of (9) (p.8): feasible points minimizing `θ` over the feasible set. -/
def solP : Set X := {x | x ∈ P.feasible ∧ ∀ x' ∈ P.feasible, P.theta x ≤ P.theta x'}

/-- `SOL_D`, the solution set of (10) (p.8): points of `𝒬°` maximizing `g` over `𝒬°`. -/
def solD : Set Y := {y | y ∈ polar P.Q ∧ ∀ y' ∈ polar P.Q, P.g y' ≤ P.g y}

/-- The KKT system (11) (p.8) at `(x, y) ∈ 𝕏 × 𝕐`:
`0 ∈ ℱ*∇h(ℱx) + c + ∂p(x) + 𝒜*y` and `y ∈ N_𝒬(𝒜x − b)`.
**Formalization Note.** `∇h(ℱx)` exists only for `ℱx ∈ int(dom h)` (h essentially smooth), so
that membership is part of the system. -/
def KKT (x : X) (y : Y) : Prop :=
  P.F x ∈ interior P.domh ∧
    (∃ v ∈ subdiff P.p x,
      LinearMap.adjoint P.F (gradient P.h (P.F x)) + P.c + v + LinearMap.adjoint P.A y = 0) ∧
    y ∈ normalCone P.Q (P.A x - P.b)

/-- The reading of "`h` essentially smooth and essentially locally strictly convex" (p.8):
`dom h` is convex, `h` is convex on `dom h`, and `h` is differentiable and strictly convex on
`int(dom h)`. (Steepness at the boundary is not required.) -/
def HReading : Prop :=
  ConvexOn ℝ P.domh P.h ∧ DifferentiableOn ℝ P.h (interior P.domh) ∧
    StrictConvexOn ℝ (interior P.domh) P.h

/-- The standing assumptions of §3.1 (p.8): `𝒬` is a convex polyhedral cone, `p` is closed proper
convex, `h` is as in `HReading`, and the KKT system (11) admits at least one solution. (The
spaces are finite-dimensional and `ℱ, 𝒜` linear by the typing.) -/
def Standing : Prop :=
  IsPolyhedralCone P.Q ∧ TensorAHPE.IsProperClosedConvex P.p ∧ P.HReading ∧ ∃ x y, P.KKT x y

/-- **Definition 4** (arXiv:2009.11272v2, p.9). The quadratic growth condition for (9) holds at
`x̄` if there are `κ > 0`, `ε > 0` with
`θ(x) ≥ θ(x̄) + κ dist²(x, SOL_P)` for all `x ∈ 𝔹_ε(x̄) ∩ {x | 𝒜x − b ∈ 𝒬}` (14). -/
def QuadGrowthAt (xbar : X) : Prop :=
  ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧ ∀ x ∈ Metric.closedBall xbar ε, x ∈ P.feasible →
    P.theta xbar + ((κ * Metric.infDist x P.solP ^ 2 : ℝ) : EReal) ≤ P.theta x

/-- **Assumption 1** (arXiv:2009.11272v2, p.9).
(a) for every `w ∈ dom h` (read: `int(dom h)`, where `∇h(w)` exists) there are `κ₁, ε₁ > 0` with
`h(w') ≥ h(w) + ⟨∇h(w), w' − w⟩ + κ₁‖w' − w‖²` for all `w' ∈ 𝔹_{ε₁}(w)` (trivial when
`w' ∉ dom h`, where `h(w') = +∞`);
(b) for every `(x, v) ∈ gph(∂p)` there are `κ₂, ε₂ > 0` with
`p(x') ≥ p(x) + ⟨v, x' − x⟩ + κ₂ dist²(x', (∂p)⁻¹(v))` for all `x' ∈ 𝔹_{ε₂}(x)`. -/
def Assumption1 : Prop :=
  (∀ w ∈ interior P.domh, ∃ κ₁ ε₁ : ℝ, 0 < κ₁ ∧ 0 < ε₁ ∧
      ∀ w' ∈ Metric.closedBall w ε₁, w' ∈ P.domh →
        P.h w + ⟪gradient P.h w, w' - w⟫ + κ₁ * ‖w' - w‖ ^ 2 ≤ P.h w') ∧
  (∀ x v, v ∈ subdiff P.p x → ∃ κ₂ ε₂ : ℝ, 0 < κ₂ ∧ 0 < ε₂ ∧
      ∀ x' ∈ Metric.closedBall x ε₂,
        ((((P.p x).toReal + ⟪v, x' - x⟫ +
            κ₂ * Metric.infDist x' (invMap (subdiff P.p) v) ^ 2 : ℝ)) : EReal) ≤ P.p x')

/-- `ζ̄ ≜ ℱx̄` of (12) (p.9), for a point `x̄` (in use, `x̄ ∈ SOL_P`). -/
def zetaBar (xbar : X) : W := P.F xbar

/-- `η̄ ≜ ℱ*∇h(ζ̄) + c` of (12) (p.9). -/
def etaBar (xbar : X) : X := LinearMap.adjoint P.F (gradient P.h (P.zetaBar xbar)) + P.c

/-- `𝒱̄ ≜ {x ∈ 𝕏 | ℱx = ζ̄}` of (12) (p.9) (the bar is part of the name, not a closure). -/
def Vbar (xbar : X) : Set X := {x | P.F x = P.zetaBar xbar}

/-- `𝒢₁(y) ≜ (∂p)⁻¹(−𝒜*y − η̄)` of (13) (p.9). -/
def G1 (xbar : X) (y : Y) : Set X :=
  invMap (subdiff P.p) (-(LinearMap.adjoint P.A y) - P.etaBar xbar)

/-- `𝒢₂(y) ≜ {x ∈ 𝕏 | y ∈ N_𝒬(𝒜x − b)}` of (13) (p.9). -/
def G2 (y : Y) : Set X := {x | y ∈ normalCone P.Q (P.A x - P.b)}

end LinConvexProblem

end

end DNNProj

end

-- Prove2me | Theorems.hex_4a.hex_c2.Thm_DNNProj_lemma_1
-- name    : DNNProj.lemma_1
-- status  : Open
-- author  : @iris
-- created : 2026-11-03T05:16:23.551624+00:00
-- url     : https://prove2.me/theorems/4ac2783d-09c1-4fa5-bd9e-9a1d1ddded45
-- title:
--   Lemma 1 — $\mathcal Fx$ is invariant over $x\in\mathrm{SOL_P}$
-- statement:
--   Under the standing assumptions of §3.1, the value $\mathcal Fx$ is the same for all optimal solutions of (9): for any $x',x''\in\mathrm{SOL_P}$,
--   $$\mathcal Fx'=\mathcal Fx''.$$
--   Consequently $\bar\zeta$, $\bar\eta$ and $\overline{\mathcal V}$ in (12) do not depend on the choice of $\bar x\in\mathrm{SOL_P}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional real Euclidean spaces 𝕏, 𝕎, 𝕐 → real inner-product spaces with [FiniteDimensional ℝ _]; reason: Lean convention; same spaces
--   - encoding: functions with values in (−∞, +∞] → EReal-valued functions; θ(x̄), p(x) at points where they are finite enter as real numbers (toReal); reason: Lean convention; the values are finite at every such point (the subdifferential there is nonempty), so no instance changes
--   - encoding: ∂f(x), the convex-analysis subdifferential → subdiff f x, empty where f x is not finite; reason: standard convention for proper functions; ∂f(x) = ∅ off dom f
--   - encoding: N_D(x), defined for x ∈ D → normalCone D x, empty for x ∉ D; reason: the convention N_D = ∂δ_D; the source only uses N_D(x) at x ∈ D or through ∂δ_D
--   - reading: h : 𝕎 → (−∞, +∞] essentially smooth and essentially locally strictly convex (undefined in the paper) → dom h convex, h convex on dom h, differentiable and strictly convex on int(dom h) (HReading); h given by its domain and its real values there; reason: the standard meaning: essential smoothness gives differentiability on int(dom h) = dom ∂h, and essential (local) strict convexity is strict convexity on the convex subsets of dom ∂h
--   - generalization: h essentially smooth, which includes steepness (‖∇h(wₖ)‖ → ∞ at the boundary of dom h) → no steepness required; reason: every essentially smooth h satisfies HReading, so the statement specializes to the source's; the KKT solvability and strict convexity on int(dom h) already force ℱx ∈ int(dom h) on SOL_P
--   - encoding: KKT system (11) with ∇h(ℱx) → KKT includes ℱx ∈ int(dom h), where ∇h(ℱx) = gradient h (ℱx) is defined; reason: ∇h(ℱx) is defined only there for essentially smooth h (∂h(w) = ∅ on the boundary)
--   - encoding: standing assumptions of §3.1, p.8 (𝒬 convex polyhedral cone, p closed proper convex, h as above, KKT system (11) solvable) → one hypothesis P.Standing bundling them; reason: the same assumptions, stated once
-- source:
--   Cui, Liang, Sun, Toh, On Degenerate Doubly Nonnegative Projection Problems, arXiv:2009.11272v2 (preprint basis), https://arxiv.org/abs/2009.11272v2, Lemma 1, p.8

open scoped RealInnerProductSpace

namespace DNNProj

variable {X W Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Lemma 1** (Cui–Liang–Sun–Toh, arXiv:2009.11272v2, p.8). Under the standing assumptions of
§3.1, the value `ℱx` is invariant over `x ∈ SOL_P`: for any `x′, x″ ∈ SOL_P`, `ℱx′ = ℱx″`. -/
theorem lemma_1 (P : LinConvexProblem X W Y) (hP : P.Standing) :
    ∀ x₁ ∈ P.solP, ∀ x₂ ∈ P.solP, P.F x₁ = P.F x₂ := by
  sorry

end DNNProj
