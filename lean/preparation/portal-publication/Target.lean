import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    let Vertex := Fin n → Bool
    let adjacent : Vertex → Vertex → Prop :=
      fun x y => ∃! i : Fin n, x i ≠ y i
    ∀ (T : Set Vertex) (m : ℕ) (endpoints : (Fin m × Bool) ↪ Vertex),
      (∀ i : Fin m, adjacent (endpoints (i, false)) (endpoints (i, true))) →
      Disjoint T (Set.range endpoints) →
      let A : Set Vertex := T ∪ Set.range endpoints
      (∀ t ∈ T, ∀ a ∈ A, ∀ b ∈ A, adjacent t a → adjacent t b → a = b) →
      ∃ f : {t : Vertex // t ∈ T} ↪ {b : Vertex // b ∉ A},
        ∀ t : {v : Vertex // v ∈ T}, adjacent t.val (f t).val
