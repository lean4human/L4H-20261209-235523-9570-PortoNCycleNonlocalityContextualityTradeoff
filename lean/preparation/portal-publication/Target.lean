import Mathlib

open Finset

/-- Joint probabilities given Alice's setting and Bob's cyclic context. -/
abbrev NCycleBellBehavior (n : ℕ) := Fin 2 → Fin n → Bool → Bool → Bool → ℝ

/-- Bob's probabilities for the ordered outcomes in context `(i, finRotate n i)`. -/
abbrev NCycleBobBehavior (n : ℕ) := Fin n → Bool → Bool → ℝ

/-- Alice's conditional probabilities given her setting. -/
abbrev NCycleAliceResponse := Fin 2 → Bool → ℝ

def NCycleIsStochastic (α : NCycleAliceResponse) : Prop :=
  (∀ x a, 0 ≤ α x a) ∧
  (∀ x, ∑ a, α x a = 1)

/-- The adjacent Bob contexts give the same marginal on their shared measurement. -/
def NCycleIsND {n : ℕ} (r : NCycleBobBehavior n) : Prop :=
  (∀ i b c, 0 ≤ r i b c) ∧
  (∀ i, ∑ b, ∑ c, r i b c = 1) ∧
  ∀ i c, ∑ b, r i b c = ∑ d, r (finRotate n i) c d

/-- Nonsignaling and nondisturbance for the joint Alice–Bob behavior. -/
def NCycleIsNSND {n : ℕ} (p : NCycleBellBehavior n) : Prop :=
  (∀ x i a b c, 0 ≤ p x i a b c) ∧
  (∀ x i, ∑ a, ∑ b, ∑ c, p x i a b c = 1) ∧
  (∀ x i a c, ∑ b, p x i a b c = ∑ d, p x (finRotate n i) a c d) ∧
  (∀ x y i b c, ∑ a, p x i a b c = ∑ a, p y i a b c) ∧
  ∀ x i j a, ∑ b, ∑ c, p x i a b c = ∑ b, ∑ c, p x j a b c

/-- By nonsignaling, the sum over Alice's outcome may use setting zero. -/
noncomputable def NCycleBobMarginal {n : ℕ} (p : NCycleBellBehavior n) :
    NCycleBobBehavior n :=
  fun i b c => ∑ a, p 0 i a b c

noncomputable def NCycleProduct {n : ℕ} (α : NCycleAliceResponse)
    (r : NCycleBobBehavior n) : NCycleBellBehavior n :=
  fun x i a b c => α x a * r i b c

/-- Bob's table induced by a single assignment to all his measurements. -/
noncomputable def NCycleDeterministic {n : ℕ} (s : Fin n → Bool) :
    NCycleBobBehavior n :=
  fun i b c => if (s i, s (finRotate n i)) = (b, c) then 1 else 0

def NCycleIsGeneralizedLocal {n : ℕ} (p : NCycleBellBehavior n) : Prop :=
  p ∈ convexHull ℝ {q | ∃ α r,
    NCycleIsStochastic α ∧ NCycleIsND r ∧ q = NCycleProduct α r}

def NCycleIsNoncontextual {n : ℕ} (r : NCycleBobBehavior n) : Prop :=
  r ∈ convexHull ℝ (Set.range (NCycleDeterministic : (Fin n → Bool) → NCycleBobBehavior n))

def NCycleIsNormalizedBell {n : ℕ} (f : (NCycleBellBehavior n →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  (∀ p, NCycleIsGeneralizedLocal p → f.1 p + f.2 ≤ 0) ∧
  (∀ p, NCycleIsNSND p → f.1 p + f.2 ≤ 1) ∧
  ∃ p, NCycleIsNSND p ∧ f.1 p + f.2 = 1

def NCycleIsNormalizedContextuality {n : ℕ}
    (t : (NCycleBobBehavior n →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  (∀ r, NCycleIsNoncontextual r → t.1 r + t.2 ≤ 0) ∧
  (∀ p, NCycleIsNSND p → t.1 (NCycleBobMarginal p) + t.2 ≤ 1) ∧
  ∃ p, NCycleIsNSND p ∧ t.1 (NCycleBobMarginal p) + t.2 = 1

/-- Conjecture 1 and equation (12) of Porto et al., arXiv:2405.02964v2. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (f : (NCycleBellBehavior n →ₗ[ℝ] ℝ) × ℝ)
    (t : (NCycleBobBehavior n →ₗ[ℝ] ℝ) × ℝ),
    NCycleIsNormalizedBell f → NCycleIsNormalizedContextuality t →
    ∀ p, NCycleIsNSND p → f.1 p + f.2 + (t.1 (NCycleBobMarginal p) + t.2) ≤ 1
