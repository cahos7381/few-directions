/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticProperChart

/-!
# A single uniform inverse theorem for every real field and every count at most twice the size
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



open Compression

variable {C : ℕ}

def Normal (K : IntermediateField ℚ ℝ) (C : ℕ) (P : Finset ℂ) (s : ℕ) : Prop :=
  Polygon K C P s ∨ (s=0 ∧ RealParts K P ∧ ∃ h, Triple P h) ∨
    Progression K P s ∨ External.Pole K P s

def Catalogue (K : IntermediateField ℚ ℝ) (C : ℕ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ F : PlaneMap, Normal K C (P.image F) s

theorem Normal.result (o : Normal K C P s) (hn : 7≤P.card) :
    General P ∧ Over K P ∧ (codes P).card+s=2*P.card := by
  rcases o with ht|⟨rfl,hf,h,H⟩|hp|ho
  · exact ht.result
  · exact ⟨H.1.general,hf.over H.1 (by omega),by rw [add_zero,H.count]⟩
  · exact hp.result
  exact ho.result hn

theorem Catalogue.result (o : Catalogue K C P s) (hn : 7≤P.card) :
    General P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
  obtain ⟨F,o⟩ := o
  have hi := card_image_of_injective P F.injective
  obtain ⟨hg,hp,hm⟩ := o.result (by omega)
  have hg' := hg.image_affine F.symm
  have hp' := over_image hp F.symm
  rw [image_affine_symm] at hg' hp'
  exact ⟨hg',hp',by rwa [hi,card_codes_affine,←card_lines] at hm⟩

theorem normal_catalogue (o : Normal K C P s) : Catalogue K C P s :=
  ⟨AffineEquiv.refl ℝ ℂ,by change Normal K C (P.image id) s;rwa [image_id]⟩

theorem polygon_catalogue (o : ∃ F : PlaneMap, Polygon K C (P.image F) s) : Catalogue K C P s := by
  obtain ⟨F,H⟩ := o
  exact ⟨F,.inl H⟩

theorem catalogue_image (o : Catalogue K C (P.image F) s) : Catalogue K C P s := by
  obtain ⟨G,H⟩ := o
  rw [image_image] at H
  exact ⟨F.trans G,H⟩

theorem disc_catalogue (hC : Compression.Sufficient C) (hg : General P) (hp : Over K P)
    (hn : 500≤P.card) (hm : (codes P).card+s=2*P.card) (hd : DiscType P) :
    Catalogue K C P s := by
  by_cases hz : 0∈P
  · have hu : UnitSet (P.erase 0) :=
      fun _ hx => (hd _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
    have he := insert_erase hz
    have hi := card_erase_of_mem hz
    have h := hC.central (s:=s) hu (by rwa [he]) (by rwa [he]) (by omega) (by rw [he];omega)
    rw [he] at h
    exact polygon_catalogue h
  have hu : UnitSet P := fun _ hx => (hd _ hx).resolve_left (fun e => hz (e ▸ hx))
  rcases hC.circular hu hn (by omega) with H|⟨h,H⟩|⟨a,g,h,k,H⟩
  · exact polygon_catalogue (H.ordinary hu hp (by omega) hm)
  · exact normal_catalogue (.inr (.inl ⟨by have := H.count;omega,
      real_parts hu hp (by omega),_,H⟩))
  exact normal_catalogue (.inr (.inr (.inl (H.progression hu hp (by omega) hm))))

theorem reduce_catalogue (hC : Compression.Sufficient C) (hg : General P) (hp : Over K P)
    (hn : 500≤P.card) (hm : (codes P).card+s=2*P.card) (ha : Alternatives P) :
    Catalogue K C P s := by
  rcases ha with hd|hr|hh|⟨p,h,ho⟩
  · exact disc_catalogue hC hg hp hn hm hd
  · have H : Model K P := .inr (.inl (parabola hr (by omega)))
    exact normal_catalogue (.inr (.inr (.inl (H.progression hm))))
  · have hu : ∀ x∈P,Hyp x := by
      by_cases hz : 0∈P
      · have hw : ∀ x∈P.erase 0,Hyp x := fun _ hx =>
          (hh _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have := card_erase_of_mem hz
        have := hyper_centre hg hz (erase_subset ..) hw
        omega
      exact fun _ hx => (hh _ hx).resolve_left (fun e => hz (e ▸ hx))
    obtain ⟨α,β,h,k,o⟩ := hyperbola hu (by omega)
    have H : Model K P := .inr (.inr ⟨_,_,_,_,o,o.trace hp (by omega)⟩)
    exact normal_catalogue (.inr (.inr (.inl (H.progression hm))))
  exact normal_catalogue (.inr (.inr (.inr (External.pole_of hg hp (by omega) hm ho))))

/-- Absolute thresholds independent of the real coordinate field. A configuration is
an admissible polygon mask (possibly with centre), three full cosets, a proper progression
on one of the three conics, or a regular polygon missing at most ten vertices with one or
two noncentral poles. Each branch has an exact and reversible test. -/
theorem universal (red : Five) :
    ∃ C N : ℕ, 1≤C ∧ ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ) s, N≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Catalogue K C P s) := by
  obtain ⟨C,hC⟩ := Compression.sufficient
  obtain ⟨N,hN⟩ := red
  refine ⟨C,max N 500,hC.1,fun K P s hn => ⟨?_,fun o => o.result (by omega)⟩⟩
  rintro ⟨hg,hp,hm⟩
  obtain ⟨F,hF⟩ := hN P hg (by omega) (by omega)
  have hi := card_image_of_injective P F.injective
  exact catalogue_image (reduce_catalogue hC (hg.image_affine F) (over_image hp F) (by omega)
    (by rw [card_codes_affine,hi,←card_lines];exact hm) hF)

end Directions.BandGap.Lift.Drop.Gram.Window
