module

public import Addenda.Configurations.StepSpoke
public import Addenda.Results.Conductor

/-!
# Distinct new directions from rational points on a radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B X T : Finset ℂ} {p q x y u v z c t : ℂ} {n D h m k : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

open Chord Conductor IntermediateField

theorem spoke_cast (hp : p ∈ spoke k) :
    -p ∈ ℚ⟮(1:ℂ)⟯ ∧ conj (-p) = -p ∧ -p ≠ 0 ∧ ‖-p‖ ≠ 1 := by
  obtain ⟨ho,hr,hc⟩ := spoke_info hp
  refine ⟨?_,by rw [map_neg,hc],neg_ne_zero.mpr ?_,by rw [norm_neg];exact ho.ne⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact neg_mem (div_mem (IntermediateField.natCast_mem _ _) (add_mem (IntermediateField.natCast_mem _ _) (one_mem _)))
  intro e
  simp [e] at hr

theorem Sector.root (a : Sector A h) (hx : x ∈ A) : ∃ r : ℕ, 0 < r ∧ x^r = 1 :=
  ⟨h,a.pos,(mem_roots a.pos).mp (a.sub hx)⟩

theorem Sector.no_mate (a : Sector A h) (hx : x ∈ A.erase 1) (hp : p ∈ spoke k)
    (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1) (he : fan (-p) x = fan (-p) y) : x = y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spoke_cast hp
  by_contra hne
  exact a.clear x hx (direction_secant_order (dvd_refl 6) (one_pow 6) h₁ h₂ h₃ h₄
    (a.root (mem_erase.mp hx).2) hy hne he).1

theorem Sector.fresh (a : Sector A h) (hx : x ∈ A.erase 1) (hp : p ∈ spoke k) :
    code (x+p) ∉ roots h := by
  have h₀ := (spoke_cast hp).2.2.2
  have hu := a.norm (mem_erase.mp hx).2
  have ht := through_partner hu h₀
  intro hd
  have hD : fan (-p) x ∈ roots h := by rwa [fan, sub_neg_eq_add]
  have hy : (partner (-p) x)^h = -1 := by
    rw [partner,div_pow,a.odd.neg_pow,(mem_roots a.pos).mp hD,
      (mem_roots a.pos).mp (a.sub (mem_erase.mp hx).2),div_one]
  have hv : (partner (-p) x)^(2*h) = 1 := by rw [pow_mul',hy];norm_num
  have hr := roots_unit (by have := a.pos; omega : 0 < 2*h)
    ((mem_roots (by have := a.pos;omega)).mpr hv)
  have he : fan (-p) x = fan (-p) (partner (-p) x) := by
    rw [ht.fan_eq hu h₀,ht.swap.fan_eq hr h₀,mul_comm]
  have hb := a.no_mate hx hp ⟨2*h,by have := a.pos;omega,hv⟩ he
  rw [←hb,(mem_roots a.pos).mp (a.sub (mem_erase.mp hx).2)] at hy
  norm_num at hy

def jointRay (z : ℂ × ℂ) := code (z.1+z.2)

theorem Sector.inject (a : Sector A h) :
    Set.InjOn jointRay ↑(A.erase 1 ×ˢ spoke k) := by
  rintro ⟨x,p⟩ hx ⟨y,q⟩ hy he
  obtain ⟨hx,hp⟩ := mem_product.mp hx
  obtain ⟨hy,hq⟩ := mem_product.mp hy
  have hf : fan (-p) x = fan (-q) y := by rw [fan,fan,sub_neg_eq_add,sub_neg_eq_add];exact he
  have hd : p = q := by
    by_contra hne
    obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := spoke_cast hp
    obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := spoke_cast hq
    have hd : (-p)^2 ≠ (-q)^2 := by
      rw [neg_sq,neg_sq]
      intro e
      have hh := (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left hne
      have h₁ := (spoke_info hp).2.1
      have h₂ := (spoke_info hq).2.1
      rw [hh,neg_re] at h₁
      linarith
    have b : Base 6 (-p) (-q) :=
      ⟨by decide,by decide,⟨1,one_pow _,hp₁,hq₁⟩,hp₂,hq₂,hp₃,hq₃,hp₄,hq₄,hd⟩
    exact a.clear x hx (b.sixth_cut (a.root (mem_erase.mp hx).2)
      (a.root (mem_erase.mp hy).2) hf).1
  subst q
  exact Prod.ext (a.no_mate hx hp (a.root (mem_erase.mp hy).2) hf) rfl

end Duo

end Directions
