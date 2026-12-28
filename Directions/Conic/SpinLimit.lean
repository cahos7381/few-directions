module

public import Directions.Conic.SpinEmbed

/-!
# Adjacent chosen vertices force at least the ambient polygon order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem normalized_power (hp : 0<m) (hn : 5≤S.card) (hu : UnitSet S)
    (h₁ : 1∈S) (h₂ : g∈S)
    (he : S.image L⊆roots m) : g^m=1 := by
  have hf : ∀ x∈S, ‖L x‖=1 := fun x hx => roots_unit hp (he (mem_image_of_mem _ hx))
  have h₀ := fixed_centre L hn hu hf
  have hc := (mem_roots hp).mp (he (mem_image_of_mem _ h₁))
  have ht := (mem_roots hp).mp (he (mem_image_of_mem _ h₂))
  have hne := unit_ne (hf _ h₁)
  rcases Symmetry.orthogonal L h₀ hn hu hf with he|he
  · have hv : L g=L 1*g := by
      calc
        _ = Symmetry.rotation (L 1) g := congrArg (fun T : PlaneMap => T g) he
        _ = _ := Symmetry.rotation_apply hne _
    rwa [hv,mul_pow,hc,one_mul] at ht
  have hv : L g=L 1*conj g := by
    calc
      _ = Symmetry.reflection (L 1) g := congrArg (fun T : PlaneMap => T g) he
      _ = _ := Symmetry.reflection_apply hne _
  rw [hv,mul_pow,hc,one_mul,←map_pow] at ht
  exact (starRingEnd ℂ).injective (ht.trans (map_one _).symm)

theorem need_factor (hp : 0<m) (hn : 5≤S.card) (hu : UnitSet S)
    (hg : IsPrimitiveRoot g h) (h₁ : 1∈S) (h₂ : g∈S)
    (he : S.image L⊆roots m) : h∣m :=
  hg.dvd_of_pow_eq_one _ (normalized_power hp hn hu h₁ h₂ he)

theorem restriction (f : Align h Q F a b r w L) (he : P.image L=S)
    (hs : S⊆roots h) (hn : 5≤S.card)
    (ht : (loose S (jump F a b^r)).card+(loose S (jump F a b^(r+1))).card≤2) :
    vacancies P 0=2 := by
  have hp := he.subset.trans hs
  have ha := f.row hp (c:=a)
  have hb := f.row hp (c:=b)
  rw [first_rank f.fst (f.slopes hp),he,f.first] at ha
  rw [he,f.second] at hb
  have hcard : P.card=S.card := by rw [←he,card_image_of_injective _ L.injective]
  have h₀ := f.regular hp
  have hs' : a∈slopeSet P := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬S⊆loose S (jump F a b^r) from by
      intro hu;have := card_le_card hu;omega)
    have hx'' : ∃ y∈S, x≠y ∧ x*y=jump F a b^r :=
      by_contra fun hh => hx' (mem_filter.mpr ⟨hx,hh⟩)
    obtain ⟨y,hy,hne,hm⟩ := hx''
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (he.symm.subset hx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (he.symm.subset hy)
    have hn' := ne_of_apply_ne L hne
    have hu' := (f.label_eq hp hu hv hn').trans (hm.trans f.first.symm)
    have ha' := label_inj F (Units.ext (mul_left_cancel₀ (unit_ne (roots_unit f.pos f.power)) hu'))
    rw [←ha']
    exact Edge.mem (show Edge P (tick P u v) u v from ⟨hu,hv,hn',rfl⟩)
  rw [second_rank f.fst f.snd (f.slopes hp) hs'] at hb
  have hx := vacancies_lower h₀ (by omega) 0
  simp only [vacancies, Nat.zero_add] at hx ⊢
  omega

end Turn

end Directions
