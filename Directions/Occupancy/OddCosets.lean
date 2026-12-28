module

public import Directions.Occupancy.Colours

/-!
# The larger colour misses a square

If the larger colour has all its squares among the same-colour products,
Kneser's theorem gives a periodic double product. Its complement contains
at least two cosets. The blanks all come from the other colour, so no one
of them can be the geometric mean of two distinct blanks. There are too
many blanks for this to happen.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Signed

variable {k : ℕ} {V X Y A H B : Finset ℂˣ} {x y z : ℂˣ}

theorem period_sub (hv : IsFiniteSubgroup V) (hs : B ⊆ V) (hne : B.Nonempty) :
    B.mulStabilizer ⊆ V := by
  obtain ⟨u,hu⟩ := hne
  intro z hz
  have h := mul_mem_mul hu hz
  rw [mul_mulStabilizer_eq_self ⟨u,hu⟩] at h
  have := hv.mul_mem (hv.inv_mem (hs hu)) (hs h)
  rwa [inv_mul_cancel_left] at this

theorem odd_period (hv : IsFiniteSubgroup V) (ho : Odd V.card)
    (hs : X ⊆ V) (hx : X.Nonempty) (hl : (X*X).card+2 ≤ 2*X.card)
    (hgap : (X*X).card < V.card) :
    let H := (X*X).mulStabilizer
    2*H.card + (X*X).card ≤ V.card ∧ 2*X.card ≤ (X*X).card + H.card := by
  let H := (X*X).mulStabilizer
  have ht := TwoAtom.prod_sub hv hs hs
  have hp : H ⊆ V := period_sub hv ht (hx.mul hx)
  have hh : IsFiniteSubgroup H := period_group (hx.mul hx)
  have hk : (X*H).card+(X*H).card ≤ (X*X).card + H.card :=
    card_mul_stabilizer_add_le hx hx
  have hx' := card_le_card (subset_mul_left X hh.one_mem)
  have hd : H.card ∣ (X*X).card := card_mulStabilizer_dvd_card (hx.mul hx)
  have hd' : H.card ∣ (X*H).card := by rw [phases_card hh]; exact dvd_mul_left _ _
  have hr : H.card ≤ 2*(X*H).card - (X*X).card :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_mul_of_dvd_right hd' _) hd)
  have hu : H.card ∣ V.card :=
    Dvd.intro_left _ ((quotient hh).exact_size hp hv).symm
  have he : H.card ≤ V.card - (X*X).card := Nat.le_of_dvd (by omega) (Nat.dvd_sub hu hd)
  rw [Nat.odd_iff] at ho
  have hle : H.card ≤ V.card - (X*X).card - H.card :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub hu hd) (dvd_refl _))
  change 2 * H.card + _ ≤ _ ∧ _ ≤ _ + H.card
  omega

theorem thin_blanks (hh : IsFiniteSubgroup H) (hb : ∀ z ∈ B, z*z ∉ restricted B)
    (hz : z ∈ B) : 2*(part B H z).card ≤ H.card + 2 := by
  by_contra! hc
  apply hb z hz
  have hs : part B H z ⊆ translate z H := inter_subset_right
  exact dense_pair square_bound_units hh hs hs part_sub part_sub (by omega)
    (self_mem_translate hh.one_mem)

theorem two_thin (hh : IsFiniteSubgroup H) (ho : Odd H.card) (hb : ∀ z ∈ B, z*z ∉ restricted B)
    (hl : H.card < B.card) : B.card + H.card ≤ (B*H).card + 1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hl)
  obtain ⟨y,hy,hn⟩ := not_subset.mp (show ¬B ⊆ translate x H from by
    intro h
    have := card_le_card h
    rw [card_translate] at this
    omega)
  have hn' : power H.card y ≠ power H.card x := fun he => hn ((power_eq hh).mp he)
  have := pair_bound hh hy hx hn'
  rw [Nat.odd_iff] at ho
  have := thin_blanks hh hb hx
  have := thin_blanks hh hb hy
  omega

theorem Coloured.cover_blanks (h : Coloured V X Y k) : blanks X Y ⊆ V :=
  sdiff_subset.trans ((Signed.diagonal_sub _).trans (TwoAtom.prod_sub h.group h.sub h.sub))

theorem Coloured.blank_rep (_h : Coloured V X Y k) (hs : X*X ⊆ samePairs X Y)
    (hz : z ∈ blanks X Y) : ∃ y ∈ Y, y*y = z := by
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  exact ⟨u,(mem_union.mp hu).resolve_left (fun hx => hn (hs (mul_mem_mul hx hx))),rfl⟩

theorem Coloured.no_mean (h : Coloured V X Y k) (hs : X*X ⊆ samePairs X Y)
    (z : ℂˣ) (hz : z ∈ blanks X Y) : z*z ∉ restricted (blanks X Y) := by
  intro hm
  obtain ⟨u,hu,v,hv,hn,he⟩ := mem_restricted.mp hm
  obtain ⟨a,ha,rfl⟩ := h.blank_rep hs hu
  obtain ⟨b,hb,rfl⟩ := h.blank_rep hs hv
  rw [mul_mul_mul_comm] at he
  have hm' : a*b ∈ V := h.group.mul_mem (h.sub (mem_union_right _ ha))
    (h.sub (mem_union_right _ hb))
  have hz' : z ∈ V := h.cover_blanks hz
  have he' := h.inj hm' hz' he
  have hn' : a ≠ b := fun e => hn (by rw [e])
  exact (mem_sdiff.mp hz).2 (mem_union_right _ (he' ▸ mul_mem_restricted ha hb hn'))

theorem Coloured.larger_missing (h : Coloured V X Y k) (hy : Y.card ≤ X.card) :
    ¬X*X ⊆ samePairs X Y := by
  intro hs
  have hcount := h.count
  have hcap := h.cap
  have hs' := card_le_card hs
  have ha := card_union_of_disjoint h.disj
  have hv := card_le_card h.sub
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hxv : X ⊆ V := (subset_union_left ..).trans h.sub
  let H := (X*X).mulStabilizer
  let B := blanks X Y
  have hh : IsFiniteSubgroup H := period_group (hx.mul hx)
  have hp : H ⊆ V := period_sub h.group (TwoAtom.prod_sub h.group hxv hxv) (hx.mul hx)
  obtain ⟨hl,hk⟩ := odd_period h.group (odd_subgroup h.group h.neg)
    hxv hx (by omega) (by omega)
  have hlarge : H.card < B.card := by unfold H B; omega
  have hl' := two_thin hh (odd_subgroup hh (fun ht => h.neg (hp ht))) (h.no_mean hs) hlarge
  have hspace : B*H ⊆ V \ (X*X) := by
    refine subset_sdiff.mpr ⟨TwoAtom.prod_sub h.group h.cover_blanks hp,?_⟩
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨b,hb,t,ht,rfl⟩ := mem_mul.mp hz
    have := mul_mem_mul hz' (hh.inv_mem ht)
    rw [show X*X*H = X*X from mul_mulStabilizer_eq_self (hx.mul hx),mul_inv_cancel_right] at this
    exact (mem_sdiff.mp hb).2 (hs this)
  have := card_le_card hspace
  rw [card_sdiff_of_subset (TwoAtom.prod_sub h.group hxv hxv)] at this
  unfold H B at *
  omega

theorem Coloured.cross_in (h : Coloured V X Y) (hy : Y.card ≤ X.card) :
    X*Y ⊆ Signed.diagonal (X ∪ Y) := by
  obtain ⟨d,hd,hn⟩ := not_subset.mp (h.larger_missing hy)
  have hm : d ∈ missing X := mem_sdiff.mpr ⟨hd,fun he => hn (mem_union_left _ he)⟩
  obtain ⟨u,hu,rfl⟩ := exists_square_of_missing hm
  have hs : X ⊆ V := (subset_union_left ..).trans h.sub
  have hunit : UnitSet (coords X) := by
    intro x hx
    have ht := coords_mono hs hx
    rw [h.group.coords_eq_roots] at ht
    exact roots_unit (card_pos.mpr h.group.nonempty) ht
  have hw := Approximation.circle_bound hunit hu (by
    intro a ha b hb he
    have hab := eq_of_missing ha hb (show a*b ∈ missing X by rwa [he])
    subst b
    have ha' := h.inj (hs ha) (hs hu) he
    exact ⟨ha',ha'⟩)
  have hl : (restricted X).card ≤ (samePairs X Y).card := card_le_card (subset_union_left ..)
  have hsize := h.size
  have := card_union_of_disjoint h.disj
  have := h.bound
  have he : Signed.diagonal (X ∪ Y) = otherPairs X Y :=
    eq_of_subset_of_card_le (subset_union_right ..) (by omega)
  rw [he]
  exact subset_union_left ..

end Phase

end Directions
