/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Selecting a common block across all products in an atlas
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ} {L W : ℕ} {U V : Finset (ℂ × ℂ)} {Zs : Products} {p y' z : ℂ}


theorem patch_reach (hp : Patch P X Y C) (hx : p ∈ X) (hy : y' ∈ Y) (hz : z ∈ Y) :
    Angles.reach p y' ≤ 4*Angles.reach p z := by
  obtain ⟨r,hr,h⟩ := hp.separated
  obtain ⟨h₁,h₂⟩ := h _ hx _ hy
  have h₃ := (h _ hx _ hz).1
  have h₄ : |(y'.re-p.re)/r| ≤ 4*|(z.re-p.re)/r| := by
    rw [abs_of_pos (by linarith : 0 < (y'.re-p.re)/r)]
    linarith only [h₂,h₃,le_abs_self ((z.re-p.re)/r)]
  rw [abs_div,abs_div,←mul_div_assoc] at h₄
  simp only [Angles.reach,Complex.sub_re]
  exact (div_le_div_iff_of_pos_right (abs_pos.mpr hr)).mp h₄

theorem atlas_gate (hat : Atlas P U Zs W C) (hne : (U \ V).Nonempty)
    (happ : ∀ Z ∈ Zs, Approved P Z.1 Z.2 V H T S k F)
    (ht : 0 < T) (hs : 0 < S) (hw : H*T ≤ W) : Gate P (U \ V) H T S k F 4 := by
  refine ⟨hs,?_,?_⟩
  · obtain ⟨⟨p,y⟩,he⟩ := hne
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨Z,hz,hp,hy,_⟩ := hat.cover he
    exact (happ Z hz p hp y hy hn).1
  intro p y z he he' h d hh hH hd hclose hpair
  obtain ⟨hroot,_⟩ := mem_sdiff.mp he
  obtain ⟨hobs,hgood⟩ := mem_sdiff.mp he'
  obtain ⟨Z,hz,hp,hy,hrow⟩ := hat.cover hroot
  have hwidth := (Nat.mul_le_mul_right T hH).trans hw
  have hz' := hrow z hobs (by unfold Close at *;omega)
  exact ⟨patch_reach (hat.patch Z hz) hp hy hz',
    (happ Z hz p hp z hz' hgood).2 hh hH hd (widen ht hclose hpair)⟩

theorem global_block (hat : Atlas P U Zs W C)
    (hrun : ∀ Z ∈ Zs, ∃ V, Run P Z.1 Z.2 H b m L k A a q F V)
    (hL : 0 < L) :
    ∃ j ∈ range L, ∃ V : Finset (ℂ × ℂ), q*V.card ≤ 3*(C*P.card^2) ∧
      ∀ Z ∈ Zs, Approved P Z.1 Z.2 V H (stride b m j) (factor A a*k*stride b m j) k F := by
  choose! V hv using hrun
  let bad := fun j => Zs.biUnion fun Z => V Z j
  have hsum : (∑ j ∈ range L, q*(bad j).card) ≤ ∑ _j ∈ range L, 3*(C*P.card^2) := by
    calc
      _ ≤ ∑ j ∈ range L, q*(∑ Z ∈ Zs, (V Z j).card) := sum_le_sum fun _ _ =>
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ Z ∈ Zs, q*(∑ j ∈ range L, (V Z j).card) := by
        simp only [mul_sum]
        rw [sum_comm]
      _ ≤ ∑ Z ∈ Zs, 3*L*(Z.1.card*Z.2.card) :=
        sum_le_sum fun Z hZ => (hv Z hZ).2
      _ ≤ _ := by
        rw [←mul_sum,sum_const,card_range,smul_eq_mul,mul_comm L,mul_assoc]
        have hh := Nat.mul_le_mul_left (3*L) hat.weight
        linarith only [hh]
  obtain ⟨j,hj,hw⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hL.ne') hsum
  refine ⟨j,hj,bad j,hw,?_⟩
  intro Z hz p hp z hz' hn
  exact (hv Z hz).1 j hj p hp z hz' (fun h => hn (mem_biUnion.mpr ⟨Z,hz,h⟩))

def precision (C : ℕ) := 6*(C+1)^2

theorem enough_edges (hu : P.card^2 ≤ C*U.card)
    (hv : precision C*V.card ≤ 3*(C*P.card^2)) :
    P.card^2 ≤ 2*(C+1)*(U \ V).card := by
  have h₁ : P.card^2 ≤ (C+1)*U.card :=
    hu.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have h₂ : 2*(C+1)*V.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3*(C+1))
    unfold precision at hv
    linarith only [hv,Nat.zero_le (P.card^2)]
  have h₃ : U.card ≤ (U \ V).card + V.card := by
    have hsub : U ⊆ U \ V ∪ V := fun z hz => by
      by_cases h : z ∈ V
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  linarith only [h₁,h₂,Nat.mul_le_mul_left (2*(C+1)) h₃]

theorem atlas_selection (hat : Atlas P U Zs W C) (hu : P.card^2 ≤ C*U.card)
    (hrun : ∀ Z ∈ Zs, ∃ V, Run P Z.1 Z.2 H b m L k A a (precision C) F V)
    (hp : 0 < P.card) (hb : 0 < b) (hL : 0 < L) (hJ : 0 < factor A a) (hk : 0 < k)
    (hw : H*stride b m L ≤ W) :
    ∃ V ⊆ U, P.card^2 ≤ 2*(C+1)*V.card ∧ ∃ T, b ≤ T ∧ T ≤ stride b m L ∧
      Gate P V H T (factor A a*k*T) k F 4 := by
  obtain ⟨j,hj,V,hloss,happ⟩ := global_block hat hrun hL
  have hd := enough_edges hu hloss
  have he : (U \ V).Nonempty := card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hd
    exact (pow_pos hp 2).not_ge hd)
  have ht := stride_le b m (mem_range.mp hj).le
  have ht' := hb.trans_le (stride_ge b m j)
  exact ⟨_,sdiff_subset,hd,_,stride_ge ..,ht,atlas_gate hat he happ ht'
    (Nat.mul_pos (Nat.mul_pos hJ hk) ht') ((Nat.mul_le_mul_left H ht).trans hw)⟩

end Directions.BandGap.Lift.Polar
