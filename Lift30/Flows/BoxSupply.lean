module

public import Lift30.Flows.AnchorBoxes
public import Lift30.Ranks.RatioField

/-! # From candidate counts to the projective number field

The hypotheses on counts are separated from the deterministic proof.
D stores heavy times, but the exceptional light labels are still counted
with their multiplicities. A translated second set of boxes gives the
same strict shortening bound throughout. -/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*}

/-- Uniform matching bound for a time window. -/
def SparseLight (v u : I → ℝ) (E : I → I → J → Prop) (D : Set ℝ)
    (ρ R : ℝ) : Prop :=
  ∃ L : Finset J, 8*(L.card : ℝ) < ρ*R ∧
    ∀ i j, i ≠ j → |secTime v u i j| < R →
      secTime v u i j ∈ D ∨ ∃ k ∈ L, E i j k

/-- A lower bound on the candidate counts in each rectangular box. -/
def RichBoxes (v u : I → ℝ) (w : Fin 6 → ℝ) (h g ρ Z t : ℝ) : Prop :=
  ∃ C : Fin 6 → Finset I, ∀ i, ρ*|t| ≤ ((C i).card : ℝ) ∧
    ∀ a ∈ C i, InBox h g (w i) (v a) (display u Z t a)

structure BoxSupply (v u : I → ℝ) (E : I → I → J → Prop) (D : Set ℝ)
    (w : Fin 6 → ℝ) (h g ρ M : ℝ) : Prop where
  centers : SixCenters h g w
  speeds : Function.Injective v
  bounded : ∀ i, |v i| ≤ 1
  matching : ∀ i j k l, E i j l → E i k l → j = k
  heavy : D ⊆ secantTimes v u
  finite : ∀ R, (heavyBelow D R).Finite
  threshold : 0 ≤ M
  sparse : ∀ R, M < R → SparseLight v u E D ρ R
  meeting : ∀ t ∈ D, M < |t| → ∃ p q, p ≠ q ∧ secTime v u p q = t ∧
    RichBoxes v u w h g ρ (u p - t*v p) t
  centered : ∀ T, M < T → RichBoxes v u w h g ρ (-h*T) T

variable {h g t Z ρ M : ℝ} {w : Fin 6 → ℝ} {v u : I → ℝ} {p q : I}
    {E : I → I → J → Prop} {D : Set ℝ}

namespace BoxSupply

variable (H : BoxSupply v u E D w h g ρ M)

include H

theorem frame (ht : M < |t|) (hbox : RichBoxes v u w h g ρ Z t)
    (hp : display u Z t p = v p ∨ |display u Z t p-h| ≤ g/16)
    (hq : display u Z t q = v q ∨ |display u Z t q-h| ≤ g/16) :
    SecantFrame v u {s | s ∈ D ∧ |s| < |t|} p q := by
  obtain ⟨C,hC⟩ := hbox
  obtain ⟨L,hL,hclock⟩ := H.sparse _ ht
  have hgeom := H.centers.geometry H.bounded (fun i => (hC i).2) hp hq
  apply six_pool_frame hgeom E L H.matching
  · intro i
    have hn := hL.trans_le (hC i).1
    exact_mod_cast hn
  · intro i j hne hf
    have hs := hf.smaller H.centers.scale.pos (abs_pos.mp (H.threshold.trans_lt ht))
    exact (hclock i j hne hs).imp_left (fun hD => ⟨hD,hs⟩)

theorem shorten (htD : t ∈ D) (ht : M < |t|) :
    ∃ p q, p ≠ q ∧ secTime v u p q = t ∧
      SecantFrame v u {s | s ∈ D ∧ |s| < |t|} p q := by
  obtain ⟨p,q,hne,he,hbox⟩ := H.meeting t htD ht
  have hn := abs_pos.mp (H.threshold.trans_lt ht)
  refine ⟨p,q,hne,he,H.frame ht hbox (.inl ?_) (.inl ?_)⟩
  · apply (div_eq_iff hn).mpr
    ring
  · apply (div_eq_iff hn).mpr
    have hh := secTime_eq H.speeds u p q
    rw [he] at hh
    linarith only [hh]

omit H in
theorem centered_height {T x : ℝ} (hg : 0 < g) (hT : 0 < T)
    (hx : |x|/(g/16) ≤ T) : |(x-(-h*T))/T-h| ≤ g/16 := by
  have he : (x-(-h*T))/T-h = x/T := by field_simp; ring
  rw [he,abs_div,abs_of_pos hT]
  apply (div_le_iff₀ hT).mpr
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hx

theorem cover (p q : I) : SecantFrame v u D p q := by
  let T := max (M+1) (max (|u p|/(g/16)) (|u q|/(g/16)))
  have hM : M < T := lt_of_lt_of_le (by linarith : M < M+1) (le_max_left _ _)
  have hT := H.threshold.trans_lt hM
  have ht : M < |T| := by rwa [abs_of_pos hT]
  have hp : |display u (-h*T) T p-h| ≤ g/16 :=
    centered_height H.centers.scale.pos hT ((le_max_left _ _).trans (le_max_right _ _))
  have hq : |display u (-h*T) T q-h| ≤ g/16 :=
    centered_height H.centers.scale.pos hT ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C,hC⟩ := H.centered T hM
  obtain ⟨L,hL,hclock⟩ := H.sparse _ ht
  have hgeom := H.centers.geometry H.bounded (fun i => (hC i).2) (.inr hp) (.inr hq)
  apply six_pool_frame hgeom E L H.matching
  · intro i
    have hn := hL.trans_le (hC i).1
    exact_mod_cast hn
  exact fun i j hne hf => hclock i j hne (hf.smaller H.centers.scale.pos hT.ne')

theorem clockCover : ClockCover v u D M :=
  ⟨H.speeds,H.heavy,H.finite,fun _ => H.shorten,fun p q _ => H.cover p q⟩

theorem ratio_numberField (hpq : p ≠ q) {τ : J → ℝ}
    (hactive : ∀ k, ∃ i j, i ≠ j ∧ E i j k)
    (he : ∀ i j k, E i j k → u i-u j = τ k*(v i-v j))
    (hr : ClockRigidity v τ E) :
    NumberField (ratioField τ) :=
  H.clockCover.ratio_numberField hpq hactive he hr

end BoxSupply

end Lift30
