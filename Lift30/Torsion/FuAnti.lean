/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuBound

/-!
# An antipodal pair puts the graph into real polar form
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

open Chord

theorem rescale {k : ℕ} {u v : ℂ} (a : Sample T x y h F)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : Scaled T x y k u v) :
    Sample T (fun i => u*x i) (fun i => v*y i) k (F.scale u⁻¹ v⁻¹) where
  hi := fun _ hi _ hj h => a.hi hi hj (mul_left_cancel₀ hu h)
  hj := fun _ hi _ hj h => a.hj hi hj (mul_left_cancel₀ hv h)
  hx _ hi := (he _ hi).1
  hy _ hi := (he _ hi).2
  proper := scale_proper a.proper (inv_ne_zero hu) (inv_ne_zero hv)
  mixed := scale_mixed a.mixed (inv_ne_zero hu) (inv_ne_zero hv)
  holds i hi := by
    rw [Form.scale_iff, inv_mul_cancel_left₀ hu, inv_mul_cancel_left₀ hv]
    exact a.holds i hi

theorem real_pole {p x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : p + x*y*p = x+y) (hn : x*y+1 ≠ 0) : conj p = p := by
  have h := congrArg (conj : ℂ → ℂ) he
  simp only [map_add, map_mul] at h
  apply mul_left_cancel₀ hn
  linear_combination x*y*h - he + (y-y*conj y*conj p)*unit_conj hx +
    (x-conj p)*unit_conj hy

theorem normal_pole (a : Sample T x y h F) (hh : 0 < h) (hc : 2 < T.card)
    (h₁ : F.Holds 1 (-1)) (h₂ : F.Holds (-1) 1) :
    ∃ p : ℂ, p ≠ 0 ∧ ‖p‖ ≠ 1 ∧ ∀ i ∈ T, Through p (x i) (y i) := by
  unfold Form.Holds at h₁ h₂
  have hd : F.d = -F.a := by linear_combination -(h₁+h₂)/2
  have he : F.c = -F.b := by linear_combination (h₂-h₁)/2
  have ha : F.a ≠ 0 := by
    intro e
    exact (a.mixed.1.resolve_left (not_not.mpr e)) (by rw [hd,e,neg_zero])
  have hb : F.b ≠ 0 := by
    intro e
    exact (a.mixed.2.resolve_left (not_not.mpr e)) (by rw [he,e,neg_zero])
  let p := -F.a / F.b
  have hn : p ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  have hp : p*F.b = -F.a := div_mul_cancel₀ _ hb
  have hr (i) (hi : i ∈ T) : p + x i*y i*p = x i+y i := by
    have e := a.holds i hi
    rw [Form.Holds,hd,he] at e
    apply mul_left_cancel₀ hb
    linear_combination (1+x i*y i)*hp - e
  have hl : ∃ i ∈ T, x i*y i+1 ≠ 0 := by
    by_contra! h
    apply hc.not_ge
    apply Form.line_zero (a := 1) (b := -1) one_ne_zero (by decide) a.hi
    intro i hi
    linear_combination (-1+p*x i)*h i hi - x i*hr i hi
  obtain ⟨i,hi,hi'⟩ := hl
  have hp' := real_pole (roots_unit hh (a.hx i hi)) (roots_unit hh (a.hy i hi)) (hr i hi) hi'
  have ho : ‖p‖ ≠ 1 := by
    intro h
    have hu := unit_conj h
    rw [hp'] at hu
    apply a.proper
    rw [hd,he]
    linear_combination (p*F.b - F.a)*hp - F.b^2*hu
  exact ⟨p,hn,ho,fun i hi => by rw [Through,hp']; exact hr i hi⟩

theorem antipodal (a : Sample T x y (2*m) F) (hm : 0 < m) {i : ι} (hi : i ∈ T)
    (h₁ : F.Holds (-x i) (-y i)) : T.card ≤ 14 := by
  have hh : 0 < 2*m := by omega
  let u := (x i)⁻¹
  let v := -(y i)⁻¹
  have hx := unit_ne (roots_unit hh (a.hx i hi))
  have hy := unit_ne (roots_unit hh (a.hy i hi))
  have hu : u ≠ 0 := inv_ne_zero hx
  have hv : v ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy)
  have hs : Scaled T x y (2*m) u v := by
    intro j hj
    rw [mem_roots hh,mem_roots hh,mul_pow,mul_pow,
      (mem_roots hh).mp (a.hx j hj),(mem_roots hh).mp (a.hy j hj)]
    simp only [u,v,(even_two_mul m).neg_pow,inv_pow,(mem_roots hh).mp (a.hx i hi),
      (mem_roots hh).mp (a.hy i hi),inv_one,one_mul]
    exact ⟨trivial,trivial⟩
  have b := rescale a hu hv hs
  have h₂ : (F.scale u⁻¹ v⁻¹).Holds 1 (-1) := by
    simpa [Form.scale_iff,u,v] using a.holds i hi
  have h₃ : (F.scale u⁻¹ v⁻¹).Holds (-1) 1 := by
    simpa [Form.scale_iff,u,v] using h₁
  by_cases hc : 2 < T.card
  · obtain ⟨p,hp,ho,he⟩ := normal_pole b hh hc h₂ h₃
    apply le_trans _ (all_bound hh hp ho)
    apply card_le_card_of_injOn (fun j => u*x j) _ b.hi
    intro j hj
    rw [mem_coe,mem_filter,(he j hj).partner_eq (roots_unit hh (b.hx j hj)) ho]
    exact ⟨b.hx j hj,b.hy j hj⟩
  omega

end Directions.BandGap.Lift.Fu
