module

public import Lift30.Ranks.RecoverRead

/-! # Compatibility of the recovered coordinates under both changes of origin -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

variable {Ω : Type*} {F : Flow Ω} {ω : Ω} {θ θ' : Ratios} {t X U : Clock}

structure Picture (F : Flow Ω) (ω : Ω) (θ : Ratios) (t X U : Clock) : Prop where
  data : Layered θ t
  order : ∀ j i k, F.Swap ω j i k → F.rank ω j i < F.rank ω j k →
    ∀ᶠ n in atTop, X n i < X n k
  link : ∀ j i k, F.Swap ω j i k →
    ∀ᶠ n in atTop, U n i-U n k = (X n i-X n k)*t n j

theorem Picture.ranked (h : Picture F ω θ t X U) (hc : F.Complete ω) (hs : F.Single ω) :
    Ranked (hc.diagram hs) X :=
  fun i k hh => h.order _ i k (hc.swap (ne_of_apply_ne _ hh.ne)) hh

theorem Picture.realizes (h : Picture F ω θ t X U) (hc : F.Complete ω) (hs : F.Single ω) :
    Realizes (hc.diagram hs) t X U :=
  fun i k hi => h.link _ i k (hc.swap hi)

def reindex (e : ℤ ≃ ℤ) (X : Clock) : Clock := fun n i => X n (e.symm i)

theorem Picture.move (h : Picture F ω θ t X U) {a : ℤ} (hr : Rotated θ θ' a) (k : ℤ) :
    Picture F (F.root ω a k) θ' (fun n j => t n (a+j))
      (reindex (F.relabel ω a k) X) (reindex (F.relabel ω a k) U) := by
  constructor
  · exact h.data.move hr
  · intro j i l
    obtain ⟨x,rfl⟩ := (F.relabel ω a k).surjective i
    obtain ⟨y,rfl⟩ := (F.relabel ω a k).surjective l
    simp only [reindex,Equiv.symm_apply_apply]
    simp only [Flow.relabel_apply,F.swap_root,F.rank_root,
      sub_lt_sub_iff_right]
    exact h.order _ x y
  intro j i l
  obtain ⟨x,rfl⟩ := (F.relabel ω a k).surjective i
  obtain ⟨y,rfl⟩ := (F.relabel ω a k).surjective l
  simp only [reindex,Equiv.symm_apply_apply]
  simp only [Flow.relabel_apply,F.swap_root]
  exact h.link _ x y

structure Eligible (F : Flow Ω) (ω : Ω) (θ : Ratios) : Prop where
  single : F.Single ω
  drifts : F.Travelling ω
  speed : Injective (F.speed ω)
  rich : Between (F.speed ω)
  peaks : Peaks θ
  picture : ∃ t X U, Picture F ω θ t X U

namespace Eligible
variable {R : Ω → Ratios} (h : Eligible F ω (R ω))
include h

theorem complete : F.Complete ω := h.drifts.complete h.speed

theorem sight (g : Picture F ω (R ω) t X U) :
    Sight (h.complete.diagram h.single) (F.speed ω) (R ω) t X U :=
  ⟨h.peaks,g.data,g.ranked _ _,g.realizes _ _,h.complete.matchings h.single,h.drifts,
    h.speed,h.rich⟩

theorem limit (g : Picture F ω (R ω) t X U) (i : ℤ) :
    Tendsto (fun n => frameX X n i) atTop (𝓝 (chart F R ω i)) := by
  rw [chart_eq h.complete h.single]
  exact (h.sight g).limit i

theorem injective : Injective (chart F R ω) := by
  obtain ⟨_,_,_,g⟩ := h.picture
  rw [chart_eq h.complete h.single]
  exact (h.sight g).injective

theorem opposite : Opposite (chart F R ω) (F.speed ω) := by
  obtain ⟨_,_,_,g⟩ := h.picture
  rw [chart_eq h.complete h.single]
  exact (h.sight g).opposite

theorem change {a k : ℤ} (h' : Eligible F (F.root ω a k) (R (F.root ω a k)))
    (hr : Rotated (R ω) (R (F.root ω a k)) a) :
    ∃ b c : ℝ, b ≠ 0 ∧ ∀ i,
      chart F R (F.root ω a k) (F.relabel ω a k i) = b*chart F R ω i+c := by
  obtain ⟨t,X,U,g⟩ := h.picture
  let e := F.relabel ω a k
  let p := e.symm 0
  let q := e.symm 1
  let A := chart F R ω
  have hn : |A q-A p| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr (h.injective.ne (e.symm.injective.ne one_ne_zero)))
  refine ⟨|A q-A p|⁻¹,-(|A q-A p|⁻¹*A p),inv_ne_zero hn,?_⟩
  intro i
  have ht := ((h.limit g i).sub (h.limit g p)).div
    ((h.limit g q).sub (h.limit g p)).abs hn
  have he : chart F R (F.root ω a k) (e i) = (A i-A p)/|A q-A p| := by
    refine tendsto_nhds_unique_of_eventuallyEq (h'.limit (g.move hr k) (e i)) ht ?_
    filter_upwards [(h.sight g).positive] with n hu
    change frameX (reindex e X) n (e i) =
      (frameX X n i-frameX X n p)/|frameX X n q-frameX X n p|
    simp only [frameX,reindex,Equiv.symm_apply_apply,← sub_div,
      sub_sub_sub_cancel_right,abs_div,abs_abs]
    exact (div_div_div_cancel_right₀ hu.ne' _ _).symm
  change chart F R (F.root ω a k) (e i) = |A q-A p|⁻¹*A i+ -(|A q-A p|⁻¹*A p)
  rw [he,div_eq_inv_mul,mul_sub,sub_eq_add_neg]

theorem drawing {Y : ℤ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hy : ∀ i, Y i = a*chart F R ω i+b) : F.Drawing ω Y (R ω) := by
  obtain ⟨t,X,U,g⟩ := h.picture
  refine ⟨t,fun n i => a*frameX X n i+b,fun n i => a*(U n i/|X n 1-X n 0|),
    g.data,?_,?_,?_⟩
  · intro j i k hs hl
    filter_upwards [g.order j i k hs hl,(h.sight g).positive] with n hn hp
    exact add_lt_add_left (mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (sub_lt_sub_right hn _) hp) ha) _
  · intro j i k hs
    filter_upwards [g.link j i k hs] with n hn
    rw [add_sub_add_right_eq_sub,← mul_sub,← mul_sub,← sub_div,hn,frameX,frameX,← sub_div,
      sub_sub_sub_cancel_right]
    ring
  intro i
  rw [hy]
  exact (tendsto_const_nhds.mul (h.limit g i)).add tendsto_const_nhds

end Eligible

end Directions.BandGap.Lift.Rank.Recover

