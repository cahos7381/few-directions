module

public import Directions.Arithmetic.Arithmetic28Models
public import Directions.JamisonExplicitMargin

/-!
# Number fields, lattice points and few directions

There is one size threshold for the general-position degree estimate,
independent of the field. With a large conic or a large convex subset the
bound instead takes the form 2n ≤ m + B(d). In degree one the only
possibility below 2n−4 consists of complete hexagonal layers.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Literal Wiring.Sectors Corona Phase
variable {K : IntermediateField ℚ ℝ} {P V A : Finset ℂ} {C d : ℕ}

namespace Arithmetic

/-- A finite set of integer points in the given Cartesian frame. -/
def IntegerPoints (P : Finset ℂ) : Prop :=
  ∀ z ∈ P, (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b)

/-- Direction condition, allowing a different affine frame. -/
abbrev RationalFrame (P : Finset ℂ) : Prop := Over (⊥ : IntermediateField ℚ ℝ) P

theorem IntegerPoints.over (hp : IntegerPoints P) : RationalFrame P := by
  apply of_coordinates
  intro z hz
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hp z hz
  unfold PointOver
  rw [ha,hb]
  exact ⟨IntermediateField.intCast_mem ..,IntermediateField.intCast_mem ..⟩

theorem rational_coordinates
    (hp : ∀ z ∈ P, (∃ a : ℚ, z.re = a) ∧ (∃ b : ℚ, z.im = b)) : RationalFrame P := by
  apply of_coordinates
  intro z hz
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hp z hz
  unfold PointOver
  rw [ha,hb]
  exact ⟨IntermediateField.algebraMap_mem _ a,IntermediateField.algebraMap_mem _ b⟩

theorem rational_slopes (hp : ∀ t : ℝ, some t ∈ slopes P → ∃ a : ℚ, t = a) :
    RationalFrame P := by
  refine ⟨AffineEquiv.refl ℝ ℂ,?_⟩
  change ∀ t : ℝ, some t ∈ slopes (P.image id) → t ∈ (⊥ : IntermediateField ℚ ℝ)
  rw [image_id]
  intro t ht
  obtain ⟨a,rfl⟩ := hp _ ht
  exact IntermediateField.algebraMap_mem _ a

/-- A finite, explicit alternative in the original direction count. -/
def HexagonBound (P : Finset ℂ) : Prop :=
  2*P.card ≤ (lines P).card+4 ∨
    6 ∣ P.card ∧ (lines P).card+6 = 2*P.card ∧
      ∃ F : PlaneMap, UnitSet (P.image F) ∧ Periodic (P.image F) 6 ∧
        Exact (codes (P.image F)) 6

theorem HexagonBound.lower (hp : HexagonBound P) : 2*P.card ≤ (lines P).card+6 := by
  rcases hp with h|⟨_,h,_⟩ <;> omega

theorem HexagonBound.not_six (hp : HexagonBound P) (hn : ¬6∣P.card) :
    2*P.card ≤ (lines P).card+4 :=
  hp.resolve_right (fun h => hn h.1)

theorem rational_conic (hp : RationalFrame P) (hg : General P) (he : OnConic P) :
    HexagonBound P :=
  or_iff_not_imp_left.mpr fun h => hp.hexagons IntermediateField.finrank_bot
    (conic_ellipse hg he (by omega)) (by omega)

theorem rational_alternatives (hp : RationalFrame P) (hg : General P) (hn : 147 ≤ P.card)
    (ha : (lines P).card ≤ 2*P.card → ∃ F : PlaneMap, Alternatives (P.image F)) :
    HexagonBound P := by
  apply or_iff_not_imp_left.mpr
  intro h
  exact hp.hexagons IntermediateField.finrank_bot (hp.only_ellipse hg hn
    (by rw [IntermediateField.finrank_bot,capacity_one];omega) (by omega) (ha (by omega))) (by omega)

theorem near_alternatives (hg : General P) (hn : 55002 ≤ P.card) (hc : Chief P 2)
    (hm : (lines P).card ≤ 2*P.card) : ∃ F : PlaneMap, Alternatives (P.image F) := by
  obtain ⟨A,ha,he,hl,_⟩ := hc
  exact Corners.alternatives_of_large_conic hg ha he (by omega) (by omega)

theorem conic_alternatives (hg : General P) (hc : 0<C) (hn : sevenThreshold (2*C) ≤ P.card)
    (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ C*A.card)
    (hm : (lines P).card ≤ 2*P.card) : ∃ F : PlaneMap, Alternatives (P.image F) := by
  have hl := (threshold_base (by omega : 0<2*C)).trans hn
  have hsize : 5≤A.card := by
    by_contra! h
    have := Nat.mul_le_mul_left C h.le
    omega
  obtain ⟨V,hv,ht,hx⟩ := Views.half_conic (hg.mono hs) hsize he
  apply alternatives (by omega : 0<2*C) hn hg hm (hv.trans hs) hx
  exact ha.trans (by rw [mul_comm 2,mul_assoc];exact Nat.mul_le_mul_left C ht)

theorem Over.alternatives [FiniteDimensional ℚ K] (hp : Over K P) (hg : General P)
    (ha : (lines P).card ≤ 2*P.card → ∃ F : PlaneMap, Alternatives (P.image F)) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) := by
  have := capacity_six (Module.finrank_pos (R:=ℚ) (M:=K))
  by_contra! h
  exact h.not_ge (hp.centre hg (seven_of_alternatives hg (by omega) (ha (by omega))))

end Arithmetic

open Arithmetic

theorem jamison_field_principal [FiniteDimensional ℚ K] (hp : Over K P)
    (hg : General P) (hc : Chief P 2) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K)+4 := by
  obtain ⟨A,ha,he,hl,_⟩ := hc
  have := hp.subset hg ha he
  omega

theorem jamison_field_near_conic [FiniteDimensional ℚ K] (hp : Over K P) (hg : General P)
    (hn : 55002≤P.card) (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ A.card+2) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) :=
  hp.alternatives hg fun hm => Corners.alternatives_of_large_conic hg hs he (by omega) (by omega)

theorem jamison_field_conic [FiniteDimensional ℚ K] (hp : Over K P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold (2*C) ≤ P.card)
    (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ C*A.card) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) :=
  hp.alternatives hg (conic_alternatives hg hc hn hs he ha)

theorem jamison_field_convex [FiniteDimensional ℚ K] (hp : Over K P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold C ≤ P.card) (hs : V⊆P)
    (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C*V.card+1) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) :=
  hp.alternatives hg fun hm => Views.improved hc hn hg hm hs hv ha

theorem jamison_field_convex_power [FiniteDimensional ℚ K] (hp : Over K P) (hg : General P)
    (hn : 0<P.card) (hs : V⊆P) (hv : ∀ x ∈ V, Vertex V x)
    (ha : 10^15*P.card^3 ≤ V.card^4) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) := by
  obtain ⟨_,hc,ht,hl⟩ := convex_power (card_le_card hs) hn ha
  exact jamison_field_convex hp hg hc ht hs hv (by omega)

theorem jamison_rational_conic (hp : RationalFrame P) (hg : General P) (hc : 0<C)
    (hn : sevenThreshold (2*C) ≤ P.card) (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ C*A.card) :
    HexagonBound P :=
  Arithmetic.rational_alternatives hp hg (by have := threshold_base (by omega : 0<2*C);omega)
    (conic_alternatives hg hc hn hs he ha)

theorem jamison_rational_near_conic (hp : RationalFrame P) (hg : General P)
    (hn : 55002≤P.card) (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ A.card+2) :
    HexagonBound P :=
  Arithmetic.rational_alternatives hp hg (by omega)
    (fun hm => Corners.alternatives_of_large_conic hg hs he (by omega) (by omega))

theorem jamison_rational_convex (hp : RationalFrame P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold C ≤ P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C*V.card+1) :
    HexagonBound P :=
  Arithmetic.rational_alternatives hp hg (by have := threshold_base hc;omega)
    (fun hm => Views.improved hc hn hg hm hs hv ha)

theorem jamison_lattice_convex (hp : IntegerPoints P) (hg : NoThreeCollinear P)
    (hv : ∀ x ∈ P, Vertex P x) (hn : 60000000000000≤P.card) :
    2*P.card ≤ (slopes P).card+6 ∧ (¬6∣P.card → 2*P.card ≤ (slopes P).card+4) := by
  have h := jamison_rational_convex hp.over (no_three_iff.mp hg) (by decide : 0<1)
    (by rwa [seven_explicit]) (Subset.refl _) hv (by omega)
  rw [card_slopes]
  exact ⟨h.lower,h.not_six⟩

/-- A single threshold independent of K. -/
theorem jamison_field_deficit :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card →
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Over K P →
        249*P.card ≤ 500*capacity (Module.finrank ℚ K) ∧
        249*P.card ≤ 4000*(Module.finrank ℚ K)^2 := by
  obtain ⟨N,h⟩ := jamison_principal_1502
  refine ⟨max N 2000,?_⟩
  intro P hg hn hm K _ hp
  have ht : (500:ℝ)*(lines P).card ≤ 751*P.card := by exact_mod_cast hm
  have hd := h P hg (by omega) (by linarith)
  have := hp.centre hg (RimSpectrum.lifted hg (by omega) (by omega) hd)
  have := capacity_le (Module.finrank ℚ K)
  constructor <;> omega

theorem jamison_field_1502 (d : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
        Module.finrank ℚ K ≤ d → Over K P → 751*P.card < 500*(lines P).card := by
  obtain ⟨N,h⟩ := jamison_field_deficit
  refine ⟨max N ((4000*d^2)/249+1),?_⟩
  intro P hg hn K _ hd hp
  by_contra! hm
  have := (h P hg (by omega) hm K hp).2
  have := Nat.pow_le_pow_left hd 2
  omega

theorem jamison_rational_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      RationalFrame P → 751*P.card < 500*(slopes P).card := by
  obtain ⟨N,h⟩ := jamison_field_1502 1
  refine ⟨N,?_⟩
  intro P hg hn hp
  rw [card_slopes]
  exact h P (no_three_iff.mp hg) hn _ IntermediateField.finrank_bot.le hp

theorem jamison_lattice_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      IntegerPoints P → 751*P.card < 500*(slopes P).card := by
  obtain ⟨N,h⟩ := jamison_rational_1502
  exact ⟨N,fun _ hg hn hp => h _ hg hn hp.over⟩

end Directions
