/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdHypTest
/-!
# All three-saving configurations of odd size over small fields
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem disc_no_centre (hp : Over K P) (hb : OrderBound K 6)
    (hg : General P) (hd : DiscType P) (hn : 26≤P.card)
    (he : (codes P).card+3=2*P.card) : UnitSet P := by
  by_cases hz : 0∈P
  · have hu : UnitSet (P.erase 0) := fun _ hx =>
      (hd _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
    have hc := card_erase_of_mem hz
    obtain ⟨t,ht⟩ := thin hu (hp.mono (erase_subset ..)) (by omega) hb
    have hv : General (insert 0 (P.erase 0)) := by rwa [insert_erase hz]
    have hh := no_small_centre ht (hv.antipodeFree hu) (by omega)
    rw [halo_count hu,insert_erase hz] at hh
    omega
  exact fun _ hx => (hd _ hx).resolve_left (fun h => hz (h ▸ hx))

theorem hyp_no_centre (hg : General P) (hd : ∀ x∈P,x=0 ∨ Hyp x) (hn : 26≤P.card)
    (he : (codes P).card+3=2*P.card) : ∀ x∈P,Hyp x := by
  by_cases hz : 0∈P
  · have hu : ∀ x∈P.erase 0,Hyp x := fun _ hx =>
      (hd _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
    have hc := card_erase_of_mem hz
    have hh := hyper_centre hg hz (erase_subset ..) hu (by omega)
    omega
  exact fun _ hx => (hd _ hx).resolve_left (fun h => hz (h ▸ hx))

def Geometric (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  Elliptic K P ∨ (∃ α δ, Parabolic P α δ) ∨
    (∃ α β k d₀, Hyperbolic P α β k d₀ ∧ β+β⁻¹∈K)

theorem Geometric.result (o : Geometric K P) (hb : OrderBound K 6) (ho : Odd P.card)
    (hn : 25≤P.card) : General P ∧ Over K P ∧ (codes P).card+3=2*P.card := by
  rcases o with h|⟨_,_,h⟩|⟨_,_,_,_,h,ht⟩
  · obtain ⟨hu,hp,hm⟩ := (ellipse hb hn ho).mpr h
    have he : OnEllipse P := ⟨AffineEquiv.refl ℝ ℂ,hu⟩
    exact ⟨he.general,hp,hm⟩
  · exact ⟨h.general,h.over K,h.count (by omega)⟩
  exact ⟨h.general,h.over ht,h.count ho⟩

theorem reduce (hg : General P) (hp : Over K P) (hb : OrderBound K 6)
    (hn : 26≤P.card) (ho : Odd P.card) (he : (codes P).card+3=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    ∃ F : PlaneMap, Geometric K (P.image F) := by
  obtain ⟨F,hF⟩ := ha
  have hv := hg.image_affine F
  have hk := over_image hp F
  have hc := card_image_of_injective P F.injective
  have hl := card_codes_affine F P
  have he' : (codes (P.image F)).card+3=2*(P.image F).card := by omega
  have ho' : Odd (P.image F).card := by rwa [hc]
  refine ⟨F,?_⟩
  rcases hF with hd|hr|hh|⟨p,r,hout⟩
  · have hu := disc_no_centre hk hb hv hd (by omega) he'
    exact .inl ((ellipse hb (by omega) ho').mp ⟨hu,hk,he'⟩)
  · exact .inr (.inl ((parabola (by omega) ho').mp ⟨hr,he'⟩))
  · have hu := hyp_no_centre hv hh (by omega) he'
    exact .inr (.inr ((hyperbola (by omega) ho').mp ⟨hu,hk,he'⟩))
  have := hb.outlier hp hout
  omega

def Models (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ F : PlaneMap, Geometric K (P.image F)

theorem small_fields (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 →
      N≤P.card → Odd P.card →
      (General P ∧ Over K P ∧ (lines P).card+3=2*P.card ↔ Models K P) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N 26,fun K P hb hn ho => ?_⟩
  constructor
  · rintro ⟨hg,hp,he⟩
    exact reduce hg hp hb (by omega) ho (by rwa [←card_lines]) (hN _ hg (by omega) (by omega))
  rintro ⟨F,hF⟩
  have hc := card_image_of_injective P F.injective
  obtain ⟨hg,hp,he⟩ := hF.result hb (by rwa [hc]) (by omega)
  have hu := hg.image_affine F.symm
  have hv := over_image hp F.symm
  rw [image_affine_symm] at hu hv
  rw [card_codes_affine,hc,←card_lines] at he
  exact ⟨hu,hv,he⟩

theorem rational (h : Five) :
    ∃ N, ∀ P : Finset ℂ, N≤P.card → Odd P.card →
      (General P ∧ Over ⊥ P ∧ (lines P).card+3=2*P.card ↔ Models ⊥ P) := by
  obtain ⟨N,hN⟩ := small_fields h
  exact ⟨N,fun _ => hN _ _ rat_bound⟩

def ThreeResidue (n : ℕ) : Prop := n%6=1 ∨ n%6=3

theorem three_minima (h : Five) :
    ∃ N, ∀ P : Finset ℂ, N≤P.card → ThreeResidue P.card →
      IsLeast {m | FrameCount ⊥ P.card m} (2*P.card-3) ∧
      IsLeast {m | LatticeCount P.card m} (2*P.card-3) ∧
      (General P ∧ Over ⊥ P ∧ (lines P).card=2*P.card-3 ↔ Models ⊥ P) := by
  obtain ⟨N,hN⟩ := rational h
  obtain ⟨M,hM⟩ := h.rational_minimum
  refine ⟨max (max N M) 7,?_⟩
  intro P hn hr
  unfold ThreeResidue at hr
  have he : Arithmetic.minimum P.card=2*P.card-3 := by
    unfold Arithmetic.minimum Arithmetic.saving
    split_ifs <;> omega
  have hm := hM P.card (by omega)
  rw [he] at hm
  refine ⟨hm.1,hm.2.2,?_⟩
  rw [←hN P (by omega) (by rw [Nat.odd_iff];omega)]
  have h₁ : (lines P).card=2*P.card-3 ↔ (lines P).card+3=2*P.card := by omega
  rw [h₁]

end Directions.BandGap.Lift.Drop.Gram.Three
