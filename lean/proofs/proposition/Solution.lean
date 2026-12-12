import Target

private abbrev Sahbi.Vertex (n : ℕ) := Fin n → Bool

private def Sahbi.adj {n : ℕ} (x y : Sahbi.Vertex n) : Prop :=
  ∃! i : Fin n, x i ≠ y i

private def Sahbi.flip {n : ℕ} (i : Fin n) (x : Sahbi.Vertex n) : Sahbi.Vertex n :=
  fun j => if j = i then !(x j) else x j

private theorem Sahbi.flip_flip {n : ℕ} (i : Fin n) (x : Sahbi.Vertex n) :
    Sahbi.flip i (Sahbi.flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [Sahbi.flip, h]

private theorem Sahbi.flip_injective {n : ℕ} (i : Fin n) :
    Function.Injective (Sahbi.flip i) := by
  intro x y h
  simpa only [Sahbi.flip_flip] using congrArg (Sahbi.flip i) h

private theorem Sahbi.flip_comm {n : ℕ} (i j : Fin n) (x : Sahbi.Vertex n) :
    Sahbi.flip i (Sahbi.flip j x) = Sahbi.flip j (Sahbi.flip i x) := by
  funext k
  simp only [Sahbi.flip]
  split_ifs <;> simp

private theorem Sahbi.adj_flip {n : ℕ} (i : Fin n) (x : Sahbi.Vertex n) :
    Sahbi.adj x (Sahbi.flip i x) := by
  refine ⟨i, ?_, ?_⟩
  · cases x i <;> simp [Sahbi.flip, *]
  · intro j hj
    by_contra h
    exact hj (by simp [Sahbi.flip, h])

private theorem Sahbi.adj_symm {n : ℕ} {x y : Sahbi.Vertex n} :
    Sahbi.adj x y → Sahbi.adj y x := by
  intro h
  obtain ⟨i, hi, hu⟩ := h
  exact ⟨i, hi.symm, fun j hj => hu j hj.symm⟩

private theorem Sahbi.adj_eq_flip {n : ℕ} {x y : Sahbi.Vertex n} (h : Sahbi.adj x y) :
    ∃ i, y = Sahbi.flip i x := by
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    cases hxi : x i <;> cases hyi : y i <;> simp [Sahbi.flip, hxi, hyi] at hi ⊢
  · have hxy : x j = y j := Classical.not_not.mp (fun hne => hj (hu j hne))
    simp [Sahbi.flip, hj, hxy]

private def Sahbi.other {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem Sahbi.other_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Sahbi.other hn i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hi : i.val = 0
  · simp [Sahbi.other, hi] at hv
  · exact hi (by simpa [Sahbi.other, hi] using hv.symm)

private noncomputable def Sahbi.mate {n m : ℕ}
    (edges : Fin m × Bool ↪ Sahbi.Vertex n) (y : Set.range edges) : Sahbi.Vertex n :=
  let p := Classical.choose y.property
  edges (p.1, !p.2)

private theorem Sahbi.mate_mem {n m : ℕ}
    (edges : Fin m × Bool ↪ Sahbi.Vertex n) (y : Set.range edges) :
    Sahbi.mate edges y ∈ Set.range edges :=
  ⟨_, rfl⟩

private theorem Sahbi.mate_injective {n m : ℕ}
    (edges : Fin m × Bool ↪ Sahbi.Vertex n) : Function.Injective (Sahbi.mate edges) := by
  intro y z h
  let q := Classical.choose y.property
  let r := Classical.choose z.property
  have hpair : (q.1, !q.2) = (r.1, !r.2) := edges.injective h
  obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hpair
  have hord : q = r := Prod.ext hfst (by simpa using hsnd)
  apply Subtype.ext
  rw [← Classical.choose_spec y.property, ← Classical.choose_spec z.property]
  exact congrArg edges hord

private theorem Sahbi.mate_adj {n m : ℕ}
    (edges : Fin m × Bool ↪ Sahbi.Vertex n)
    (he : ∀ i, Sahbi.adj (edges (i, false)) (edges (i, true))) (y : Set.range edges) :
    Sahbi.adj y.val (Sahbi.mate edges y) := by
  let q := Classical.choose y.property
  change Sahbi.adj y.val (edges (q.1, !q.2))
  rw [← Classical.choose_spec y.property]
  change Sahbi.adj (edges q) (edges (q.1, !q.2))
  rcases q with ⟨i,b⟩
  cases b
  · exact he i
  · exact Sahbi.adj_symm (he i)

private theorem Sahbi.matching {n m : ℕ} (hn : 2 ≤ n)
    (T : Set (Sahbi.Vertex n)) (edges : Fin m × Bool ↪ Sahbi.Vertex n)
    (he : ∀ i, Sahbi.adj (edges (i, false)) (edges (i, true)))
    (hdis : Disjoint T (Set.range edges))
    (hT : ∀ t ∈ T, ∀ a ∈ T ∪ Set.range edges, ∀ b ∈ T ∪ Set.range edges,
      Sahbi.adj t a → Sahbi.adj t b → a = b) :
    ∃ f : T ↪ {b : Sahbi.Vertex n // b ∉ T ∪ Set.range edges},
      ∀ t : T, Sahbi.adj t.val (f t).val := by
  classical
  let A : Set (Sahbi.Vertex n) := T ∪ Set.range edges
  let B := {b : Sahbi.Vertex n // b ∉ A}
  let : Fintype B := Fintype.ofFinite B
  let r : T → B → Prop := fun t b => Sahbi.adj t.val b.val
  suffices h : ∀ S : Finset T, S.card ≤
      (Finset.univ.filter fun b => ∃ t ∈ S, r t b).card by
    obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp h
    exact ⟨⟨f,hf⟩,hr⟩
  intro S
  let N : Finset B := Finset.univ.filter fun b => ∃ t ∈ S, r t b
  let bounce (i : Fin n) (y : A) : Sahbi.Vertex n :=
    if h : y.val ∈ T then Sahbi.flip (Sahbi.other hn i) y.val
    else Sahbi.mate edges ⟨y.val, y.property.resolve_left h⟩
  have bounce_inj (i : Fin n) {y y' : A}
      (h : bounce i y = bounce i y')
      (hy : y.val ∈ T → bounce i y ∉ A)
      (hy' : y'.val ∈ T → bounce i y' ∉ A) : y = y' := by
    apply Subtype.ext
    by_cases ht : y.val ∈ T <;> by_cases ht' : y'.val ∈ T
    · simp only [bounce, dite_eq_left ht, dite_eq_left ht'] at h
      exact Sahbi.flip_injective _ h
    · have hb : bounce i y' ∈ A := by
        simp only [bounce, dite_eq_right ht']
        exact Or.inr (Sahbi.mate_mem edges _)
      exact False.elim (hy ht (h.symm ▸ hb))
    · have hb : bounce i y ∈ A := by
        simp only [bounce, dite_eq_right ht]
        exact Or.inr (Sahbi.mate_mem edges _)
      exact False.elim (hy' ht' (h ▸ hb))
    · simp only [bounce, dite_eq_right ht, dite_eq_right ht'] at h
      exact congrArg (fun z : Set.range edges => z.val) (Sahbi.mate_injective edges h)
  let y (s : S) (i : Fin n) := Sahbi.flip i s.val.val
  have bounce_properties (s : S) (i : Fin n) (h : y s i ∈ A) :
      Sahbi.adj (y s i) (bounce i ⟨y s i, h⟩) ∧
      bounce i ⟨y s i,h⟩ ∉ T ∧
      (y s i ∈ T → bounce i ⟨y s i,h⟩ ∉ A) := by
    by_cases ht : y s i ∈ T
    · have hnA : Sahbi.flip (Sahbi.other hn i) (y s i) ∉ A := by
        intro hc
        have hback : Sahbi.adj (y s i) s.val.val :=
          Sahbi.adj_symm (Sahbi.adj_flip i s.val.val)
        have heq := hT (y s i) ht _ hc _ (Or.inl s.val.property)
          (Sahbi.adj_flip _ _) hback
        have hs : Sahbi.flip i (y s i) = s.val.val := Sahbi.flip_flip i s.val.val
        have eq_flip : Sahbi.flip (Sahbi.other hn i) (y s i) = Sahbi.flip i (y s i) :=
          heq.trans hs.symm
        have hi := congrFun eq_flip i
        have hm := Sahbi.other_ne hn i
        cases hi' : (y s i) i <;> simp [Sahbi.flip, hm.symm, hi'] at hi
      simp only [bounce, dite_eq_left ht]
      refine ⟨Sahbi.adj_flip _ _, fun hTz => hnA (Or.inl hTz), fun _ => hnA⟩
    · simp only [bounce, dite_eq_right ht]
      exact ⟨Sahbi.mate_adj edges he ⟨y s i, h.resolve_left ht⟩,
        hdis.notMem_of_mem_right (Sahbi.mate_mem edges _),
        fun hTz => False.elim (ht hTz)⟩
  let send (s : S) (i : Fin n) : Sahbi.Vertex n :=
    if h : y s i ∈ A then Sahbi.flip i (bounce i ⟨y s i,h⟩) else y s i
  have send_ok (s : S) (i : Fin n) : send s i ∉ A ∧ Sahbi.adj s.val.val (send s i) := by
    by_cases h : y s i ∈ A
    · obtain ⟨hb, ht, _⟩ := bounce_properties s i h
      obtain ⟨j, hj⟩ := Sahbi.adj_eq_flip hb
      have hji : j ≠ i := by
        intro e
        subst j
        rw [hj, show Sahbi.flip i (y s i) = s.val.val from Sahbi.flip_flip i _] at ht
        exact ht s.val.property
      have hsend : send s i = Sahbi.flip j s.val.val := by
        simp only [send, dite_eq_left h, hj]
        unfold y
        rw [Sahbi.flip_comm i j, Sahbi.flip_flip]
      rw [hsend]
      refine ⟨?_, Sahbi.adj_flip _ _⟩
      intro hbad
      have hbad' := hT s.val.val s.val.property _ hbad _ h
        (Sahbi.adj_flip j _) (Sahbi.adj_flip i _)
      have hcontra := congrFun hbad' i
      cases hsi : s.val.val i <;> simp [y, Sahbi.flip, hji.symm, hsi] at hcontra
    · simp only [send, dite_eq_right h]
      exact ⟨h, Sahbi.adj_flip _ _⟩
  let F : S × Fin n → N × Fin n := fun ⟨s,i⟩ =>
    let b : B := ⟨send s i, (send_ok s i).1⟩
    (⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.val, s.property, (send_ok s i).2⟩⟩, i)
  have injective : Function.Injective F := by
    rintro ⟨s,i⟩ ⟨t,j⟩ h
    have hdir : i = j := congrArg Prod.snd h
    subst j
    have hsends : send s i = send t i :=
      congrArg (fun q : N × Fin n => q.1.val.val) h
    have hflip := congrArg (Sahbi.flip i) hsends
    have heq : s.val.val = t.val.val := by
      by_cases hs : y s i ∈ A <;> by_cases ht : y t i ∈ A
      · simp only [send, dite_eq_left hs, dite_eq_left ht, Sahbi.flip_flip] at hflip
        have he := bounce_inj i hflip (bounce_properties s i hs).2.2
          (bounce_properties t i ht).2.2
        exact Sahbi.flip_injective i (congrArg Subtype.val he)
      · simp only [send, dite_eq_left hs, dite_eq_right ht, Sahbi.flip_flip, y] at hflip
        exact False.elim ((bounce_properties s i hs).2.1 (hflip.symm ▸ t.val.property))
      · simp only [send, dite_eq_right hs, dite_eq_left ht, Sahbi.flip_flip, y] at hflip
        exact False.elim ((bounce_properties t i ht).2.1 (hflip ▸ s.val.property))
      · simp only [send, dite_eq_right hs, dite_eq_right ht, y, Sahbi.flip_flip] at hflip
        exact hflip
    exact Prod.ext (Subtype.ext (Subtype.ext heq)) rfl
  have hcounts := Fintype.card_le_of_injective F injective
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcounts
  exact Nat.le_of_mul_le_mul_right hcounts (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro n hn T m endpoints he hd hT
  exact Sahbi.matching hn T endpoints he hd hT
