module

public import Directions.Margin.Mantle27TorusProjection

/-!
# The square comparison modulo four for projective coordinates
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

/-- Homogeneous coordinates for a rotated double root. -/
def weight (a b x : ℂ) := (a*x-b)^2*x⁻¹

variable {a b x s : ℂ} {m : ℕ}

theorem weight_mem (ha : a ∈ O) (hb : b ∈ O) (hx : x ∈ O) (hi : x⁻¹ ∈ O) :
    weight a b x ∈ O :=
  O.mul_mem (O.pow_mem (O.sub_mem (O.mul_mem ha hx) hb) _) hi

theorem weight_next {F : Frobenius m} (ha : a ∈ cycl m) (hb : b ∈ cycl m)
    (hx : Sign (x^m)) :
    weight (F.φ a) (F.φ b) (x^(m+2)) ∈ O := by
  obtain ⟨h₁,h₂,_⟩ := signed_mem F.odd.pos rfl hx
  exact weight_mem (cycl_le F.odd (F.mem ha)) (cycl_le F.odd (F.mem hb))
    (O.pow_mem h₁ _) (by rw [← inv_pow];exact O.pow_mem h₂ _)

theorem adjusted (F : Frobenius m) (ha : a ∈ cycl m) (hs : Sign s) :
    ∃ c ∈ O, a^2-s*F.φ a = 2*c := by
  obtain ⟨d,hd,hd'⟩ := F.congr ha
  rcases hs with rfl|rfl
  · exact ⟨-d,O.neg_mem (cycl_le F.odd hd),by rw [hd'];ring⟩
  exact ⟨a^2+d,O.add_mem (O.pow_mem (cycl_le F.odd ha) _) (cycl_le F.odd hd),by rw [hd'];ring⟩

theorem weight_congr (F : Frobenius m) (ha : a ∈ cycl m) (hb : b ∈ cycl m)
    (hx : Sign (x^m)) :
    ((weight a b x)^2-x^m*weight (F.φ a) (F.φ b) (x^(m+2)))/4 ∈ O := by
  obtain ⟨h₁,h₂,hn⟩ := signed_mem F.odd.pos rfl hx
  obtain ⟨c,hc,hc'⟩ := adjusted F ha hx
  obtain ⟨d,hd,hd'⟩ := adjusted F hb (show Sign (-1) from .inr rfl)
  let w := c*x^2 - a*b*x + d
  have hw : w ∈ O := O.add_mem (O.sub_mem (O.mul_mem hc (O.pow_mem h₁ _))
    (O.mul_mem (O.mul_mem (cycl_le F.odd ha) (cycl_le F.odd hb)) h₁)) hd
  have he : (a*x-b)^2-(F.φ a*x^(m+2)-F.φ b)=2*w := by
    rw [pow_add]
    unfold w
    linear_combination x^2*hc' + hd'
  have hsq : (a*x-b)^4-(F.φ a*x^(m+2)-F.φ b)^2 = 4*w*((a*x-b)^2-w) := by
    linear_combination ((a*x-b)^2+(F.φ a*x^(m+2)-F.φ b)-2*w)*he
  have hu : ((weight a b x)^2-x^m*weight (F.φ a) (F.φ b) (x^(m+2)))/4 =
      w*((a*x-b)^2-w)*(x⁻¹)^2 := by
    unfold weight
    rw [pow_add x m] at hsq ⊢
    have hn' := hx.ne
    field_simp
    linear_combination hsq
  rw [hu]
  exact O.mul_mem (O.mul_mem hw (O.sub_mem
    (O.pow_mem (O.sub_mem (O.mul_mem (cycl_le F.odd ha) h₁) (cycl_le F.odd hb)) _) hw))
    (O.pow_mem h₂ _)

namespace Place

variable (M : Place)

theorem good_next {p q : ℂ} (hs : Sign s) (hp : p ∈ O) (hq : q ∈ O)
    (hn : p ≠ 0) (hc : (p^2-s*q)/4 ∈ O)
    (hu : p⁻¹ ∈ M.localRing) : q⁻¹ ∈ M.localRing := by
  apply M.inv_mem hq
  intro h
  have ht : M.small (p^2-s*q) := by
    have h₁ : M.small (2:ℂ) := M.two
    have h₂ := M.mul (show (2:ℂ) ∈ O by simp) h₁
    have h₃ := M.mul hc h₂
    convert h₃ using 1
    ring
  have hm : s ∈ O := by
    rcases hs with rfl|rfl
    · exact O.one_mem
    exact O.neg_mem O.one_mem
  exact M.nonzero_power (n:=2) hp (M.nonsmall hn hu) (by simpa using M.add ht (M.mul hm h))

theorem bad_weight (ha : a ∈ O) (hb : b ∈ O)
    (hx : x ∈ O) (hi : x⁻¹ ∈ O) (hn : x ≠ 0)
    (h : (weight a b x)⁻¹ ∉ M.localRing) : M.small (a*x-b) := by
  by_contra hh
  have hi' : ¬ M.small x⁻¹ := M.nonsmall (inv_ne_zero hn) (by rw [inv_inv];exact M.extends_O hx)
  have ht := O.sub_mem (O.mul_mem ha hx) hb
  exact h (M.inv_mem (weight_mem ha hb hx hi)
    (M.outside_mul (O.pow_mem ht _) hi (M.nonzero_power ht hh) hi'))

theorem unique_bad {y : ℂ} (hm : Odd m) (ha : a ∈ O) (hb : b ∈ O)
    (hp : ¬M.small a ∨ ¬M.small b)
    (hx : Sign (x^m)) (he : x^m = y^m)
    (h₁ : (weight a b x)⁻¹ ∉ M.localRing)
    (h₂ : (weight a b y)⁻¹ ∉ M.localRing) : x = y := by
  obtain ⟨hx',hi,hn⟩ := signed_mem hm.pos rfl hx
  obtain ⟨hy',hj,hy⟩ := signed_mem hm.pos he.symm hx
  have hu := M.bad_weight ha hb hx' hi hn h₁
  have hv := M.bad_weight ha hb hy' hj hy h₂
  by_contra hne
  have hd := separated hm hx rfl he.symm hne
  have hs : M.small a := by
    have hw := M.sub hu hv
    rw [show a*x-b-(a*y-b) = a*(x-y) by ring] at hw
    have hl := M.mul hd hw
    rwa [mul_left_comm,inv_mul_cancel₀ (sub_ne_zero.mpr hne),mul_one] at hl
  have ht := M.sub (M.mul hx' hs) hu
  rw [show x*a-(a*x-b)=b by ring] at ht
  exact hp.elim (fun h => h hs) (fun h => h ht)

end Place
end Dyadic

end Directions.Biquad
