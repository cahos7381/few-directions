module

public import Addenda.Angles.ChordFiveModels
public import Addenda.Results.JamisonPinnedDistance

/-!
# Odd reflection gives four equal chords, attained in every odd multiple of five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Five

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Four

theorem reflected {n : ℕ} (hn : Odd n) (hax : reflection F 1 ^ n = 1)
    (hF : ¬round F) (ho : Odd h) (hs : P ⊆ roots h) : BoundedPairs (P.image F) 8 := by
  intro r hr
  have hv : edges (P.image F) r ⊆ layerImage F h r (1,1) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,_,he⟩ := mem_edges.mp hp
    change x ∈ _ at hx
    change y ∈ _ at hy
    change ‖x-y‖ = r at he
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr
      ⟨hs hs',hs ht'⟩,by simpa using he⟩,by simp⟩
  exact (card_le_card hv).trans (card_image_le.trans (aligned hn hax hF hr ho
    (by simp) (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2) (fun _ hp => (mem_filter.mp hp).2)))

theorem symmetric_stretch : reflection stretch 1 = 1 := by
  rw [reflection,one_mul,div_one,mul_one,div_eq_one_iff_eq (tilt_ne stretch_anisotropic)]
  have he (t : ℂ) : stretch.linear t = stretch t := by rw [affine_linear stretch t,stretch_zero,add_zero]
  have h₁ : stretch.linear 1 = 1 := by rw [he]; apply Complex.ext <;> simp [stretch]
  have h₂ : stretch.linear I = ↑(Real.sqrt 5) * I := by
    rw [he]; apply Complex.ext <;> simp [stretch]
  simp only [tilt,hol,anti,h₁,h₂,← mul_assoc]
  norm_num [mul_comm I (↑(Real.sqrt 5) : ℂ),mul_assoc]
  ring

theorem stretched_four (ho : Odd h) (hd : 5 ∣ h) :
    (∀ r : ℝ, 0 < r → (unordered (stretched h) r).card ≤ 4) ∧
      (unordered (stretched h) (Real.sqrt 5)).card = 4 := by
  have hmax (r : ℝ) (hr : 0 < r) : (unordered (stretched h) r).card ≤ 4 := by
    have hp : (edges (stretched h) r).card ≤ 8 :=
      reflected (by decide : Odd 1) (by rw [symmetric_stretch,one_pow])
        stretch_anisotropic ho (Subset.refl _) r hr
    rw [count_twice] at hp
    omega
  refine ⟨hmax,le_antisymm (hmax _ (by positivity)) ?_⟩
  obtain ⟨hv,hp⟩ := fifth_pinned ho.pos hd
  have hb := star_count hv (by positivity : 0 < Real.sqrt 5)
  rw [hp,count_twice] at hb
  omega

end Chord.Five

end Directions
