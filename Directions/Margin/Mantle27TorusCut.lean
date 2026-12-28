module

public import Directions.Margin.Mantle27TorusTerminalBound

/-!
# The two kinds of deleted coincidences are incompatible in a large sample
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable (Q : Quad) {S : Finset (ℂ × ℂ)} {h : ℕ} {x y : ℂ}

theorem P_root (hh : 0 < h) (hx : x ∈ Directions.roots h) :
    x ∈ O ∧ x⁻¹ ∈ O ∧ x ≠ 0 :=
  signed_mem hh ((Directions.mem_roots hh).mp hx) (.inl rfl)

theorem no_y_axis (hh : 0 < h) (hx : x ∈ Directions.roots h)
    (he : Q.e/2 ∈ O) (hy : y ≠ 0) (h : Q.Holds x y) :
    ¬ Q.Holds x (-y) := by
  intro hg
  have hh' := Q.axis_unit hy h hg
  obtain ⟨hx',hi,_⟩ := P_root hh hx
  have hp : P x ∈ O := O.add_mem (O.sub_mem hx' (by simp)) hi
  apply half_not_mem
  convert O.mul_mem hp he using 1
  linear_combination -hh'/2

theorem cut (hh : 0 < h) (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h)
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    ∃ T ⊆ S, Q.Strong T ∧ S.card ≤ T.card+12 ∧ T.card ≤ (ordinary T).card+4 ∧
      (Q.Integral → S.card ≤ T.card + if Q.e/2 ∈ O then 8 else 4) := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ Q.e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,h₀,hg,hprice,heq⟩ := rectangle_data hm hm Q.hd Q.hf hm hne
  have hiff {x y : ℂ} (hn : x ≠ 0) : A.F.Holds x y ↔ Q.Holds x y :=
    (heq x y).trans (Q.rect hn).symm
  have hx' (p) (hp : p ∈ S) := (P_root hh (hx p hp)).2.2
  have hy' (p) (hp : p ∈ S) := (P_root hh (hy p hp)).2.2
  have he' (p) (hp : p ∈ S) := (hiff (hx' p hp)).mpr (he p hp)
  obtain ⟨h₁,h₂⟩ := rectangle_signs hm hm Q.hd Q.hf hm hne heq hx' hy' he'
  have h₃ := Frame.sign_set_card h₀ hg (Frame.twin_nonsplit hr hp) he' (Arcs.of_roots hh hx hy)
    (s:=-1) (t:=-1) (.inr rfl) (.inr rfl) (by norm_num)
  rw [hprice] at h₃
  let Y := signSet A.F S 1 (-1)
  let Z := signSet A.F S (-1) (-1)
  let T := S \ (Y ∪ Z)
  have ht : T ⊆ S := sdiff_subset
  have hsub : Y ∪ Z ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  have hcard : S.card ≤ T.card + Y.card+Z.card := by
    have h' : T.card = S.card-(Y ∪ Z).card := card_sdiff_of_subset hsub
    have := card_union_le Y Z
    omega
  change Y.card ≤ 4 at h₂
  change Z.card ≤ 8 at h₃
  refine ⟨T,ht,?_,by omega,?_,?_⟩
  · intro p hp s hs h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    apply hn
    have hm : A.F.Holds (s*p.1) ((-1)*p.2) := by
      rw [neg_one_mul]
      exact (hiff (mul_ne_zero hs.ne (hx' p hp))).mpr h
    rcases hs with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hm⟩)
  · let U := T.filter (fun p => ¬p.1^2 ≠ -1)
    have hu : U ⊆ signSet A.F S (-1) 1 := by
      intro p hp
      obtain ⟨hp,hh⟩ := mem_filter.mp hp
      have hn := hx' p (ht hp)
      apply mem_filter.mpr
      refine ⟨ht hp,?_⟩
      rw [neg_one_mul,one_mul,hiff (neg_ne_zero.mpr hn),Holds]
      have hv : P (-p.1) = P p.1 := by
        unfold P
        field_simp
        linear_combination -2*(of_not_not hh)
      rw [hv]
      exact he p (ht hp)
    have h₄ := (card_le_card hu).trans h₁
    have h₅ : (ordinary T).card + U.card = T.card :=
      card_filter_add_card_filter_not (s:=T) (fun p => p.1^2 ≠ -1)
    omega
  intro hi
  split
  · rename_i hE
    have hv : Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hg⟩ := mem_filter.mp hp
      rw [one_mul,neg_one_mul,hiff (hx' p hp)] at hg
      exact Q.no_y_axis hh (hx p hp) hE (hy' p hp) (he p hp) hg
    rw [hv,card_empty] at hcard
    omega
  rename_i hE
  have hv : Z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    rw [neg_one_mul,neg_one_mul,hiff (neg_ne_zero.mpr (hx' p hp))] at hg
    obtain ⟨hu,hv,hw⟩ := P_root hh (hy p hp)
    exact hE (Q.both_even hi hw hu hv (he p hp) hg)
  rw [hv,card_empty] at hcard
  omega

end Dyadic.Quad

end Directions.Biquad
