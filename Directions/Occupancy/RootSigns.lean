module

public import Directions.Occupancy.RootPencil

/-!
# Sign changes in the power maps on an even polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mobius

variable {h m : ℕ} {S T : Finset ℂ} {X Y : ℂ → ℂ} {x y A B C a b c s t : ℂ}

theorem nonzero_sign (hs : s*s = 1) : s ≠ 0 := by intro he;simp [he] at hs

theorem flip (hs : s*s = 1) (hx : x = 1 ∨ x = -1) : x = s ∨ x = -s := by
  rcases sq_eq_one_iff.mp ((sq s).trans hs) with rfl|rfl <;> simp [hx,or_comm]

theorem pin (hs : s*s = 1) (ht : t*t = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : A*B ≠ C) (hn : x+y*C ≠ 0)
    (hx' : x^m = 1 ∨ x^m = -1) (hy' : y^m = 1 ∨ y^m = -1)
    (h : A+x*y*B = x+y*C) (hb : t*b = B) (hc : t*c = s*C)
    (he : s*A+x^(m+1)*y^(m+1)*b = x^(m+1)+y^(m+1)*c) :
    x^m = s ∧ y^m = t := by
  rw [pow_succ,pow_succ] at he
  rcases flip hs hx' with hx'|hx' <;> rcases flip ht hy' with hy'|hy'
  · exact ⟨hx',hy'⟩
  all_goals rw [hx',hy'] at he
  · exfalso
    have ha : A = x := by
      apply mul_left_cancel₀ (nonzero_sign hs)
      linear_combination (s*h+he+s*x*y*hb-y*hc)/2
    apply mul_ne_zero hy (sub_ne_zero.mpr hd)
    linear_combination h + (y*B-1)*ha
  · exfalso
    have ha : A = y*C := by
      apply mul_left_cancel₀ (nonzero_sign hs)
      linear_combination (s*h+he+s*x*y*hb+y*hc)/2
    apply mul_ne_zero hx (sub_ne_zero.mpr hd)
    have hh : y*B = 1 := by
      apply mul_left_cancel₀ hx
      linear_combination h-ha
    linear_combination B*x*ha + x*C*hh
  exfalso
  apply hn
  apply mul_left_cancel₀ (nonzero_sign hs)
  linear_combination (he-s*h-s*x*y*hb-y*hc)/2

namespace Graph

theorem signs (g : Graph S (2*m) X Y A B C) (hm : 0 < m) :
    ∃ s t : ℂ, s*s = 1 ∧ t*t = 1 ∧ ∃ T ⊆ S,
      S.card ≤ 4*T.card ∧ ∀ i ∈ T, (X i)^m = s ∧ (Y i)^m = t := by
  obtain ⟨s,hs,U,hU,hu,hf⟩ := Polar.big_half (S := S) (fun i => (X i)^m)
    (fun _ hi => Polar.half_sign hm (g.left _ hi))
  obtain ⟨t,ht,T,hT,hv,hg⟩ := Polar.big_half (S := U) (fun i => (Y i)^m)
    (fun _ hi => Polar.half_sign hm (g.right _ (hU hi)))
  exact ⟨s,t,hs,ht,T,hT.trans hU,by omega,fun i hi => ⟨hf i (hT hi),hg i hi⟩⟩

theorem stable (g : Graph S (2*m) X Y A B C) (hm : 0 < m) (he : Even m)
    (hn : ∀ i ∈ S, X i+Y i*C ≠ 0) (hs : 8 < S.card) :
    ∃ s t : ℂ, ∀ i ∈ S, (X i)^m = s ∧ (Y i)^m = t := by
  have hh : 0 < 2*m := by omega
  have hd : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨a,b,c,hr⟩ := transport (A := A) (B := B) (C := C) hh hd
  obtain ⟨s,t,h₁,h₂,T,hT,hl,hf⟩ := g.signs hm
  have he (i) (hi : i ∈ S) := hr _ (g.left _ hi) _ (g.right _ hi) (g.rel _ hi)
  obtain ⟨rfl,hb,hc⟩ := g.quadratic (a := a) (b := b) (c := c) (t := t)
    (nonzero_sign h₁) hT (by omega) (fun i hi => by
      simpa only [pow_succ,(hf i hi).1,(hf i hi).2] using he i (hT hi))
  refine ⟨s,t,fun i hi => ?_⟩
  have hx := g.left _ hi
  have hy := g.right _ hi
  exact pin h₁ h₂ (unit_ne (roots_unit hh hx)) (unit_ne (roots_unit hh hy)) g.det (hn i hi)
    (Polar.half_sign hm hx) (Polar.half_sign hm hy) (g.rel i hi) hb hc (he i hi)

end Graph

end Mobius

end Directions
