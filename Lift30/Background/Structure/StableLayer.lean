module

public import Lift30.Background.Structure.StableBudget
public import Directions.NearMinimum.PairedFans

/-!
# Normalizing the principal ellipse to a single root layer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P A : Finset ℂ} {D h : ℕ} {f : ℂ → Prop}

theorem Principal.turn {c : ℂ} (g : Principal P A (fun z => ‖z‖ = 1) D)
    (hu : ‖c‖ = 1) : Principal (P.image (multiplyBy c (unit_ne hu)))
      (A.image (multiplyBy c (unit_ne hu))) (fun z => ‖z‖ = 1) D := by
  let G := multiplyBy c (unit_ne hu)
  refine ⟨Or.inl rfl,image_mono G g.sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [multiplyBy_apply,norm_mul,hu,one_mul]
    exact g.onCurve _ hy
  · intro x hx
    rw [← image_sdiff _ _ G.injective] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa [G,norm_mul,hu] using g.offCurve _ hy
  have h₀ : G 0 = 0 := by simp [G]
  have he : (((P.image G \ A.image G).erase 0).image symmetry) =
      (((P \ A).erase 0).image symmetry).image (c^2 * ·) := by
    rw [←image_sdiff _ _ G.injective,←h₀,←image_erase G.injective,image_image,image_image]
    simp only [G,Function.comp_def,multiplyBy_apply,symmetry,mul_pow,mul_zero]
  rw [he]
  exact card_image_le.trans_lt g.count

structure Layered (P A : Finset ℂ) (D h : ℕ) : Prop where
  main : Principal P A (fun z => ‖z‖ = 1) D
  pos : 0 < h
  layer : OneLayer A h
  near : A.card+2*(D-1) ≤ P.card
  big : 6000000*D^7 ≤ A.card
  two : 2 ≤ D
  limit : (codes P).card ≤ D*P.card

theorem Principal.layered (g : Principal P A f D) (hd : 2 ≤ D)
    (hn : 9000000*D^7 ≤ P.card) (hm : (codes P).card ≤ D*P.card)
    (he : A.card+2*(D-1) ≤ P.card) :
    ∃ (G : PlaneMap) (h : ℕ), Layered (P.image G) (A.image G) D h := by
  obtain ⟨ha,hb,rfl⟩ := g.chord_budget hd hn hm (g.almost_full he)
  have h₀ := Nat.one_le_pow 7 D (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hu : ‖x⁻¹‖ = 1 := by rw [norm_inv,g.onCurve x hx,inv_one]
  let G := multiplyBy x⁻¹ (unit_ne hu)
  have hg : Principal (P.image G) (A.image G) (fun z => ‖z‖ = 1) D := g.turn hu
  have h₁ : 1 ∈ A.image G :=
    mem_image.mpr ⟨x,hx,inv_mul_cancel₀ (unit_ne (g.onCurve _ hx))⟩
  have ha' := card_image_of_injective A G.injective
  have hp' := card_image_of_injective P G.injective
  have hb' : 2*(codes (A.image G)).card < 3*(A.image G).card := by
    rwa [card_codes_affine,ha']
  obtain ⟨h,hh,hl|⟨t,ht⟩⟩ := circle_structure hg.onCurve h₁
    (by unfold productThreshold;omega) (by omega)
  · exact ⟨G,h,hg,hh,hl,by omega,by omega,hd,by rwa [card_codes_affine,hp']⟩
  have := ht.size hh (unit_ne (hg.onCurve _ ht.mem))
  rw [ht.card] at hb'
  omega

end LinearBound

end Directions
