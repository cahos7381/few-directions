module

public import Directions.Arithmetic.Arithmetic28Wheel
public import Directions.Occupancy.ApexCount
public import Directions.Conic.PetalSample

/-!
# Exact spectrum over a specified real subfield in the principal range

Fix the size and the exact count m, not only a budget on m. Both
directions of the test work over arbitrary real intermediate fields.
The necessity uses directions over K in a real affine chart and the
sufficiency produces point coordinates over K.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Arithmetic Corona Phase Turn.Shapes Turn.Petals Literal

namespace Arithmetic

variable {K : IntermediateField ℚ ℝ} {P : Finset ℂ} {n m k h q : ℕ}

def SpectrumTest (K : IntermediateField ℚ ℝ) (n m : ℕ) : Prop :=
  (∃ k h : ℕ, 0<k ∧ Admissible K h ∧ n≤k*h ∧ m+h=2*(k*h)) ∨
    ∃ q h, Feasible n m q h ∧ Admissible K (2*(q*h))

theorem Over.spectrum (hp : Over K P) (hg : General P) (he : EllipseOrCentre P)
    (hm : (lines P).card+7≤2*P.card) : SpectrumTest K P.card (lines P).card := by
  rcases he.cases with ⟨F,hF⟩|⟨p,hp',e⟩
  · have hu : UnitSet (P.image F) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact hF _ hy
    have hn := card_image_of_injective P F.injective
    have hn' := card_lines_affine F P
    obtain ⟨h,k,hx,hl,he,_⟩ := period_frame hu (by omega)
    rw [hn] at hl
    rw [hn'] at he
    have hk : 0<k := Nat.pos_of_ne_zero (fun hk => by rw [hk,zero_mul] at hl;omega)
    refine .inl ⟨k,h,hk,?_,hl,he⟩
    apply hp.admissible F (by omega) hx.periodic (Subset.refl _)
    rw [card_codes_affine,←card_lines]
    have := directions_pos (P:=P) (by omega)
    omega
  obtain ⟨q,h,hs,ht⟩ := centred_cyclic hg hp' e hm
  obtain ⟨he,hq,ho,hu⟩ := hs.parameters
  exact .inr ⟨q,h,⟨he,hq,ho,hu,ht⟩,hp.pattern_order hs⟩

theorem ordinary_exact (hk : 0<k) (ha : Admissible K h)
    (hn : n≤k*h) (he : m+h=2*(k*h)) (hm : m+5≤2*n) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (∀ x∈P, PointOver K x) ∧ (lines P).card=m := by
  have hh : 0<h := by have := ha.1;omega
  obtain ⟨g,F,hg,hd,hf⟩ := ha.realize (k+1)
  have hl : n ≤ (layers g h k).card := by
    rwa [layers_size hh (unit_ne hg) hd (by omega)]
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hl
  have hs' : S⊆layers g h (k+1) := by
    intro x hx
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_layers.mp (hS hx)
    exact mem_layers.mpr ⟨i,by omega,y,hy,rfl⟩
  obtain ⟨hell,hpt⟩ := hf _ hs'
  refine ⟨S.image F,(card_image_of_injective _ F.injective).trans hc,hell.general,hpt,?_⟩
  rw [card_lines_affine,card_lines]
  by_cases h1 : k=1
  · subst k
    rw [one_mul] at hn he
    have hsub : S⊆roots h := by
      intro x hx
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_layers.mp (hS hx)
      simpa [show i=0 by omega] using hy
    exact (OneLayer.of_dense hh hsub (by omega)).card hh |>.trans (by omega)
  have hsample : Sample S g h k (k*h-n) :=
    ⟨hg,fun i hi hi' => hd i hi (by omega),by omega,by omega,hS,by omega⟩
  exact hsample.count.trans (by have := dir_add (by omega : 2≤k) h;omega)

theorem SpectrumTest.attain (hs : SpectrumTest K n m) (hm : m+5≤2*n) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (∀ x∈P, PointOver K x) ∧ (lines P).card=m := by
  rcases hs with ⟨k,h,hk,ha,hn,he⟩|⟨q,h,hf,ha⟩
  · exact ordinary_exact hk ha hn he hm
  exact centred_attain ha hf hm

/-- Slopes after a real affine change of coordinates. -/
def FrameCount (K : IntermediateField ℚ ℝ) (n m : ℕ) : Prop :=
  ∃ P : Finset ℂ, P.card=n ∧ NoThreeCollinear P ∧ Over K P ∧ (slopes P).card=m

/-- The same count with coordinates in the specified field. -/
def FieldCount (K : IntermediateField ℚ ℝ) (n m : ℕ) : Prop :=
  ∃ P : Finset ℂ, P.card=n ∧ NoThreeCollinear P ∧ (∀ z∈P, PointOver K z) ∧ (slopes P).card=m

theorem FieldCount.frame (hs : FieldCount K n m) : FrameCount K n m := by
  obtain ⟨P,hc,hg,hp,hl⟩ := hs
  exact ⟨P,hc,hg,of_coordinates hp,hl⟩

theorem SpectrumTest.field (hs : SpectrumTest K n m) (hm : m+5≤2*n) : FieldCount K n m := by
  obtain ⟨P,hc,hg,hp,hl⟩ := hs.attain hm
  exact ⟨P,hc,no_three_iff.mpr hg,hp,by rw [card_slopes,hl]⟩

theorem principal_spectrum :
    ∃ N : ℕ, ∀ n m : ℕ, N≤n → 500*m≤751*n →
      ∀ K : IntermediateField ℚ ℝ, FrameCount K n m → SpectrumTest K n m := by
  obtain ⟨N,h⟩ := jamison_principal_1502
  refine ⟨max N 2000,?_⟩
  rintro n m hn hm K ⟨P,rfl,hg,hp,rfl⟩
  rw [card_slopes] at hm ⊢
  have hg' := no_three_iff.mp hg
  have ht : (500:ℝ)*(lines P).card ≤ 751*P.card := by exact_mod_cast hm
  have hd := h P hg' (by omega) (by linarith)
  exact hp.spectrum hg' (RimSpectrum.lifted hg' (by omega) (by omega) hd) (by omega)

end Arithmetic

theorem jamison_field_spectrum :
    ∃ N : ℕ, ∀ n m : ℕ, N≤n → 500*m≤751*n →
      ∀ K : IntermediateField ℚ ℝ,
        (FrameCount K n m ↔ SpectrumTest K n m) ∧
        (FieldCount K n m ↔ SpectrumTest K n m) := by
  obtain ⟨N,h⟩ := principal_spectrum
  refine ⟨max N 2000,?_⟩
  intro n m hn hm K
  have h1 := h n m (by omega) hm K
  have h2 : SpectrumTest K n m → FieldCount K n m := fun hs => hs.field (by omega)
  exact ⟨⟨h1,fun hs => (h2 hs).frame⟩,⟨fun hs => h1 hs.frame,h2⟩⟩

end Directions
