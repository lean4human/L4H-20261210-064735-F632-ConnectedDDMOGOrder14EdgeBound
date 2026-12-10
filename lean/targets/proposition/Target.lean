import Mathlib

open scoped BigOperators

open Classical in
/-- Sum of incoming labels minus the sum of outgoing labels. -/
noncomputable def DDMOG14.weight {V : Type} [Fintype V]
    (D : Digraph V) (f : V → ℤ) (x : V) : ℤ :=
  (∑ y, if y ∈ {y | D.Adj y x} then f y else 0) -
    (∑ y, if y ∈ {y | D.Adj x y} then f y else 0)

/-- Bijection onto the consecutive labels from 1 to the number of vertices. -/
def DDMOG14.IsConsecutiveLabeling {V : Type} [Fintype V] (f : V → ℤ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ))

/-- The weights of a difference distance magic labeling agree at all vertices. -/
def DDMOG14.IsDDMLabeling {V : Type} [Fintype V] (D : Digraph V) (f : V → ℤ) : Prop :=
  DDMOG14.IsConsecutiveLabeling f ∧ ∃ k : ℕ, ∀ x : V, DDMOG14.weight D f x = (k : ℤ)

open Classical in
/-- In an orientation, each underlying edge contributes one directed edge. -/
noncomputable def DDMOG14.edgeCount {V : Type} [Fintype V] (D : Digraph V) : ℕ :=
  Fintype.card {e : V × V // D.Adj e.1 e.2}

/-- The lower bound conjectured for the fourteen-vertex construction in Figure 6. -/
def wishpool_target_prop : Prop :=
  ∀ (D : Digraph (Fin 14)) (f : Fin 14 → ℤ),
    Std.Asymm D.Adj →
      (SimpleGraph.fromRel (fun u v => D.Adj u v ∨ D.Adj v u)).Connected →
      DDMOG14.IsDDMLabeling D f → 24 ≤ DDMOG14.edgeCount D
