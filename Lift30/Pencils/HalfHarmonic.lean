/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfNormalize

/-!
# No harmonic four-tuple has odd torsion order
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {a b x y u z w : ℂ}

theorem no_harmonic (hd : Odd d) (ha : a∈roots d) (hb : b∈roots d)
    (hx : x∈roots d) (hy : y∈roots d) (hab : a≠b) (hxy : x≠y) (hax : a≠x)
    (hby : b≠y) (he : (a-x)*(b-y)= -((a-y)*(b-x))) : False := by
  obtain ⟨σ,hσ⟩ := power_galois hd.pos (Nat.coprime_two_left.mpr hd)
  have hs := congrArg σ he
  simp only [map_mul,map_neg,map_sub,hσ _ ha,hσ _ hb,hσ _ hx,hσ _ hy] at hs
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hax) (sub_ne_zero.mpr hby))
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hxy))
  linear_combination (a+y)*(b+x)*he - hs

theorem harmonic_impossible (hd : Odd d) (hf : F.Proper) (hu : u≠0) (hne : z≠w)
    (he : z*w=u^2) (hp : Reads d F u) (hn : Reads d F (-u))
    (hz : Reads d F z) (hw : Reads d F w) : False := by
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hn
  obtain ⟨x,hx,hx'⟩ := hz
  obtain ⟨y,hy,hy'⟩ := hw
  have hw₁ : u≠w := by rintro rfl;exact hne (mul_right_cancel₀ hu (he.trans (sq _)))
  have hz₁ : u≠z := by rintro rfl;exact hne (mul_left_cancel₀ hu ((sq _).symm.trans he.symm))
  have hw₂ : -u≠w := by
    rintro h
    apply hne
    apply mul_right_cancel₀ (show w≠0 by rw [←h];exact neg_ne_zero.mpr hu)
    rw [he,←h];ring
  have hz₂ : -u≠z := by
    rintro h
    apply hne
    apply mul_left_cancel₀ (show z≠0 by rw [←h];exact neg_ne_zero.mpr hu)
    rw [he,←h];ring
  have h₀ := Packing.cross hf ha' hb' hx' hy'
  have h₁ : (u-z)*(-u-w)= -((u-w)*(-u-z)) := by linear_combination 2*he
  apply no_harmonic hd ha hb hx hy
    (fun h => hu (neg_eq_self.mp (hf.unique hb' (h ▸ ha'))))
    (fun h => hne (hf.unique hx' (h.symm ▸ hy')))
    (fun h => hz₁ (hf.unique ha' (h.symm ▸ hx')))
    (fun h => hw₂ (hf.unique hb' (h.symm ▸ hy')))
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hw₁) (sub_ne_zero.mpr hz₂))
  linear_combination h₀ + (a-y)*(b-x)*h₁

theorem distinct_labels (hd : 0<d) (hc : Nat.Coprime 6 d)
    (hu : u∈roots 6) (hv : w∈roots 6) (ha : a∈roots d) (hb : b∈roots d)
    (hne : u≠w) : u*a≠w*b := by
  intro h
  apply hne
  apply Polar.injective_power (by decide) hc.symm hu hv
  have h' := congrArg (fun t : ℂ => t^d) h
  simpa only [mul_pow,(mem_roots hd).mp ha,(mem_roots hd).mp hb,mul_one] using h'

end Residue
end HalfFan

end Directions.BandGap.Lift

