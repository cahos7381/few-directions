module

public import Lift30.Flows.ClockSeed

/-! # Greedy choice of heavy anchors

A forbidden-neighbor set includes all partners in the light matchings.
Only its one-particle cardinality bound is needed. Disjoint pools and
noncollinearity are deterministic geometric hypotheses. -/

@[expose] public section

namespace Lift30

variable {I J : Type*}

/-- Select one candidate from every pool, rejecting the bad neighbors of
the two targets and all previously selected candidates. -/
theorem select_anchors [Fintype J] (p q : I) (C : J → Finset I)
    (B : I → Finset I) (m : ℕ) (R : I → I → Prop) (hsym : ∀ ⦃x y⦄, R x y → R y x)
    (hbad : ∀ x, (B x).card ≤ m)
    (hsize : ∀ i, (Fintype.card J + 2)*m < (C i).card)
    (hgood : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, y ∉ B x → R x y) :
    ∃ f : J → I, (∀ i, f i ∈ C i ∧ f i ∉ B p ∧ f i ∉ B q) ∧
      ∀ i j, i ≠ j → R (f i) (f j) := by
  classical
  have step : ∀ s : Finset J, ∃ f : J → I,
      (∀ i ∈ s, f i ∈ C i ∧ f i ∉ B p ∧ f i ∉ B q) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R (f i) (f j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => p, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,hr⟩ := ih
      let U := s.biUnion (fun j => B (f j))
      have hU : U.card ≤ Fintype.card J*m := by
        have h := Finset.sum_le_card_nsmul s (fun j => (B (f j)).card)
          m (fun j _ => hbad (f j))
        rw [smul_eq_mul] at h
        exact (Finset.card_biUnion_le.trans h).trans
          (Nat.mul_le_mul_right _ s.card_le_univ)
      have hlt : (U ∪ (B p ∪ B q)).card < (C i).card := by
        apply lt_of_le_of_lt _ (hsize i)
        calc
          _ ≤ U.card + (B p ∪ B q).card := Finset.card_union_le _ _
          _ ≤ Fintype.card J*m + (m+m) := Nat.add_le_add hU
            ((Finset.card_union_le _ _).trans (Nat.add_le_add (hbad p) (hbad q)))
          _ = (Fintype.card J+2)*m := by ring
      obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hne : ∀ j ∈ s, j ≠ i := fun j hj h => hi (h ▸ hj)
      have hrel : ∀ j ∈ s, R (f j) y := by
        intro j hj
        apply hgood j i (hne j hj) _ (hf j hj).1 _ hy
        intro hbad'
        exact hy' (Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨j,hj,hbad'⟩)))
      refine ⟨Function.update f i y,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [Function.update_self]
          exact ⟨hy, fun h => hy' (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
            (.inl h)))),fun h => hy' (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
            (.inr h))))⟩
        rw [Function.update_of_ne (hne j hj)]
        exact hf j hj
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · have hk' := (Finset.mem_insert.mp hk).resolve_left hjk.symm
          rw [Function.update_self,Function.update_of_ne (hne k hk')]
          exact hsym (hrel k hk')
        rw [Function.update_of_ne (hne j hjs)]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [Function.update_self]
          exact hrel j hjs
        rw [Function.update_of_ne (hne k hk)]
        exact hr j hjs k hk hjk
  obtain ⟨f,hf,hr⟩ := step Finset.univ
  exact ⟨f,fun i => hf i (Finset.mem_univ _),
    fun i j => hr i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

/-- A finite family of matchings produces a forbidden set of at most its
cardinality at each particle. Empty entries may be filled with the particle
itself, which is harmless for the upper bound. -/
theorem forbidden_sets (E : I → I → J → Prop) (L : Finset J)
    (hmatch : ∀ x y z k, E x y k → E x z k → y = z) :
    ∃ B : I → Finset I, (∀ x, (B x).card ≤ L.card) ∧
      ∀ x y k, k ∈ L → E x y k → y ∈ B x := by
  classical
  have h : ∀ x k, ∃ z, ∀ y, E x y k → y = z := by
    intro x k
    by_cases he : ∃ y, E x y k
    · obtain ⟨z,hz⟩ := he
      exact ⟨z,fun y hy => hmatch x y z k hy hz⟩
    exact ⟨x,fun y hy => (he ⟨y,hy⟩).elim⟩
  choose g hg using h
  exact ⟨fun x => L.image (g x), fun _ => Finset.card_image_le,
    fun x y k hk he => Finset.mem_image.mpr ⟨k,hk,(hg x k y he).symm⟩⟩

/-- A target has three distinct visible pools on the opposite side. -/
def OppositePools (C : J → Finset I) (W : I → I → Prop) (p : I) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ l, l = i ∨ l = j ∨ l = k → ∀ x ∈ C l, p ≠ x ∧ W p x

/-- Deterministic geometry of the candidate pools. The window W describes
which pairs are known to lie in the relevant time range. -/
structure PoolGeometry (v u : I → ℝ) (C : J → Finset I) (W : I → I → Prop)
    (p q : I) : Prop where
  pairwise : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ W x y
  general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ C i, ∀ y ∈ C j, ∀ z ∈ C k,
    secTime v u x y ≠ secTime v u x z
  left : OppositePools C W p
  right : OppositePools C W q

theorem secTime_symm (v u : I → ℝ) (x y : I) :
    secTime v u x y = secTime v u y x := by
  unfold secTime
  rw [← neg_sub (u y) (u x), ← neg_sub (v y) (v x), neg_div_neg_eq]

variable {v u : I → ℝ} {C : J → Finset I} {W : I → I → Prop}
    {D : Set ℝ} {p q : I}

theorem PoolGeometry.frame [Fintype J] (h : PoolGeometry v u C W p q)
    (B : I → Finset I) (m : ℕ)
    (hbad : ∀ x, (B x).card ≤ m)
    (hsize : ∀ i, (Fintype.card J+2)*m < (C i).card)
    (hclock : ∀ x y, x ≠ y → W x y → y ∉ B x → secTime v u x y ∈ D) :
    SecantFrame v u D p q := by
  let R : I → I → Prop := fun x y => x ≠ y ∧ secTime v u x y ∈ D
  have hsym : ∀ ⦃x y⦄, R x y → R y x := by
    intro x y he
    exact ⟨he.1.symm,by rw [secTime_symm]; exact he.2⟩
  have hgood : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, y ∉ B x → R x y := by
    intro i j hij x hx y hy hB
    obtain ⟨hne,hw⟩ := h.pairwise i j hij x hx y hy
    exact ⟨hne,hclock x y hne hw hB⟩
  obtain ⟨f,hf,hr⟩ := select_anchors p q C B m R hsym hbad hsize hgood
  have seen : ∀ z, OppositePools C W z → (∀ i, f i ∉ B z) →
      SeesTriple v u D (Set.range f) z := by
    rintro z ⟨i,j,k,hij,hik,hjk,hop⟩ hB
    have hall : ∀ l, l = i ∨ l = j ∨ l = k → secTime v u z (f l) ∈ D := by
      intro l hl
      obtain ⟨hne,hw⟩ := hop l hl (f l) (hf l).1
      exact hclock _ _ hne hw (hB l)
    exact ⟨f i,Set.mem_range_self _,f j,Set.mem_range_self _,f k,Set.mem_range_self _,
      (hr i j hij).1,(hr i k hik).1,(hr j k hjk).1,
      hall i (.inl rfl),hall j (.inr (.inl rfl)),hall k (.inr (.inr rfl))⟩
  refine ⟨Set.range f,?_,?_,seen p h.left (fun i => (hf i).2.1),
    seen q h.right (fun i => (hf i).2.2)⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact (hr i j (fun e => hij (congrArg f e))).2
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hik hjk
    exact h.general i j k (fun e => hij (congrArg f e)) (fun e => hik (congrArg f e))
      (fun e => hjk (congrArg f e)) _ (hf i).1 _ (hf j).1 _ (hf k).1

/-- For six pools a lower bound of eight times the number of light labels
is enough, with no simultaneous matching-density assumption. -/
theorem six_pool_frame {C₆ : Fin 6 → Finset I} (h : PoolGeometry v u C₆ W p q)
    (E : I → I → J → Prop) (L : Finset J)
    (hmatch : ∀ x y z k, E x y k → E x z k → y = z)
    (hsize : ∀ i, 8*L.card < (C₆ i).card)
    (hclock : ∀ x y, x ≠ y → W x y →
      secTime v u x y ∈ D ∨ ∃ k ∈ L, E x y k) :
    SecantFrame v u D p q := by
  obtain ⟨B,hbad,hB⟩ := forbidden_sets E L hmatch
  apply h.frame B L.card hbad (by simpa using hsize)
  intro x y hne hw hy
  rcases hclock x y hne hw with ok | ⟨k,hk,he⟩
  · exact ok
  exact (hy (hB x y k hk he)).elim

end Lift30
