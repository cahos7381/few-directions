module

public import Directions.Arithmetic.Arithmetic28Degree
public import Directions.Arithmetic.Corona28Period
public import Directions.Occupancy.ViewBridge
public import Directions.Conic.JetMaximum

/-!
# Number fields and the 2n range on conics

The full rotational order controls the deficit. In the centred case the
odd order can be doubled without increasing its Euler totient. This pays
for the extra point without changing the uniform bound.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Pointwise Classical

namespace Directions.Arithmetic

open Corona Phase Turn.Petals Grid
variable {K : IntermediateField ℚ ℝ} {P A : Finset ℂ} {n m : ℕ}

theorem directions_pos (hn : 1<P.card) : 0 < (lines P).card := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hn
  rw [card_lines]
  exact card_pos.mpr ⟨_,code_sub_mem ha hb ne⟩

theorem conic_ellipse (hg : General P) (he : OnConic P) (hm : (lines P).card+5≤2*P.card) :
    OnEllipse P := by
  have hn : 5≤P.card := by
    have := Jet.lower hg (by omega)
    omega
  rcases NormalConic.of_onConic hg hn he with e|⟨F,e⟩
  · exact e
  have hu : 2*(P.image F).card ≤ (codes (P.image F)).card+4 := by
    rcases e with hp|hh
    · apply le_trans _ (Nat.add_le_add_left (by decide : 3≤4) _)
      apply para_lower
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact hp y hy
    apply hyper_lower
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hh y hy
  rw [card_image_of_injective _ F.injective,card_codes_affine,←card_lines] at hu
  omega

theorem period_frame (hu : UnitSet P) (hm : (lines P).card+5≤2*P.card) :
    ∃ h k : ℕ, Exact (codes P) h ∧ P.card ≤ k*h ∧ (lines P).card+h = 2*(k*h) ∧
      (P.card = k*h → Periodic P h) := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have hP : (lines (coords A)).card=(restricted A).card := by
    rw [card_lines,card_codes_units hu]
  rw [hP,card_coords] at hm
  have hall := Turn.has_all hu hm
  have hA : A.Nonempty := card_pos.mp (by omega)
  let H := (A*A).mulStabilizer
  have f : Completion A H (A*H) := ⟨hA,rfl,rfl,by rw [hall];omega⟩
  rw [codes_units hu,←hall,hP,←hall,card_coords]
  refine ⟨H.card,(phases H.card A).card,exact_neg (full_order (hA.mul hA)),?_,?_,?_⟩
  · exact (card_le_card f.contain).trans_eq f.size
  · exact f.balance.trans (congrArg (2*·) f.size)
  intro he c hc z hz
  have hfill := eq_of_subset_of_card_le f.contain (f.size.trans he.symm).le
  rw [←f.group.coords_eq_roots] at hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_coords.mpr (show w*x∈A by rw [mul_comm];exact hfill.symm.subset (mul_mem_mul hx hw))

variable [FiniteDimensional ℚ K]

/-- Divisibility, capacity and the case of equality below 2n−4. -/
theorem Over.ellipse_data (hp : Over K P) (he : OnEllipse P)
    (hm : (lines P).card+5≤2*P.card) :
    ∃ (F : PlaneMap) (h k : ℕ), 5≤h ∧ h.totient ∣ 2*Module.finrank ℚ K ∧
      UnitSet (P.image F) ∧ Exact (codes (P.image F)) h ∧
      P.card ≤ k*h ∧ (lines P).card+h = 2*(k*h) ∧ (P.card = k*h → Periodic (P.image F) h) := by
  obtain ⟨F,hF⟩ := he
  have hu : UnitSet (P.image F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hF _ hy
  have hn := card_image_of_injective P F.injective
  have hn' := card_lines_affine F P
  obtain ⟨h,k,hx,hl,he,hs⟩ := period_frame hu (by omega)
  rw [hn] at hl hs
  rw [hn'] at he
  exact ⟨F,h,k,by omega,hp.period F (directions_pos (by omega)) (by omega) hx.periodic,hu,hx,hl,he,hs⟩

theorem Over.ellipse (hp : Over K P) (he : OnEllipse P) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) := by
  have := capacity_six (Module.finrank_pos (R:=ℚ) (M:=K))
  by_cases hm : (lines P).card+5≤2*P.card
  · obtain ⟨_,h,_,_,hd,_,_,hl,heq,_⟩ := hp.ellipse_data he hm
    have := le_capacity Module.finrank_pos hd
    omega
  omega

theorem Over.conic (hp : Over K P) (hg : General P) (he : OnConic P) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) := by
  have := capacity_six (Module.finrank_pos (R:=ℚ) (M:=K))
  by_cases hm : (lines P).card+5≤2*P.card
  · exact hp.ellipse (conic_ellipse hg he hm)
  omega

theorem Over.centre (hp : Over K P) (hg : General P) (he : EllipseOrCentre P) :
    2*P.card ≤ (lines P).card+capacity (Module.finrank ℚ K) := by
  rcases he.cases with hel|⟨p,hp',e⟩
  · exact hp.ellipse hel
  have := capacity_six (Module.finrank_pos (R:=ℚ) (M:=K))
  by_contra! hl
  have hm : (lines P).card+7 ≤ 2*P.card := by omega
  obtain ⟨q,h,hs,ht⟩ := centred_cyclic hg hp' e hm
  obtain ⟨_,hq,ho,hu⟩ := hs.parameters
  obtain ⟨hh,hx,F,_,hc,_⟩ := pattern_codes hs
  have hper : Periodic (codes (P.image F)) h := by rw [hc];exact hx.periodic
  have hd := hp.period F (directions_pos (by omega)) (by omega) hper
  have hh' := le_capacity Module.finrank_pos (show (2*h).totient ∣ 2*Module.finrank ℚ K by
    rw [Nat.totient_two_mul_of_odd ho];exact hd)
  rw [Nat.sub_mul,one_mul,mul_assoc] at ht
  omega

/-- An arbitrary conic subset already supplies a bound with no size threshold. -/
theorem Over.subset (hp : Over K P) (hg : General P) (hs : A⊆P) (he : OnConic A) :
    2*A.card ≤ (lines P).card+capacity (Module.finrank ℚ K) := by
  have hu := (hp.mono hs).conic (hg.mono hs) he
  have hm := card_le_card (codes_mono hs)
  rw [←card_lines,←card_lines] at hm
  omega

end Directions.Arithmetic
