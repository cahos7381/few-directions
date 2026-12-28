module

public import Directions.Conic.LoomRibbon

/-!
A real projection interval clips each of the two conic branches in only
a bounded number of consecutive runs.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Sweep Sweep.Equation
variable {P X Y A B V U T : Finset ℂ} {x y z : ℂ} {a b c r t : ℝ} {k i j : ℕ} {d : Bool}
    {f : Branch} {G : Finset ℝ}

def clip (P : Finset ℂ) (t a b : ℝ) := P.filter fun z => a ≤ level t z ∧ level t z ≤ b

theorem in_clip : x ∈ clip P t a b ↔ x ∈ P ∧ a ≤ level t x ∧ level t x ≤ b := mem_filter

open Polynomial in
def lineGraph (t a : ℝ) : Branch :=
  ⟨C t*Polynomial.X + C a,0,1,deg_plus ((deg_times (by simp : (C t).natDegree ≤ 0)
    (by simp : (Polynomial.X : ℝ[X]).natDegree ≤ 1)).trans (by decide)) (by simp),by simp,by simp⟩

theorem line_height (t a x : ℝ) :
    (lineGraph t a).height x = Real.exp (t*x+a) := by
  simp [Branch.height,Branch.valid,Branch.value,lineGraph]

def passes (f : Branch) (t a b x : ℝ) :=
  ¬f.height x < (lineGraph t a).height x ∧ ¬(lineGraph t b).height x < f.height x

theorem passes_iff (hh : IsHit f x) :
    passes f t a b x.re ↔ a ≤ level t x ∧ level t x ≤ b := by
  unfold passes
  rw [hh,line_height,line_height,Real.exp_lt_exp,Real.exp_lt_exp]
  unfold level
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem guard_passes (f : Branch) (t a b : ℝ) :
    Guard 78 (fun x y => passes f t a b x ↔ passes f t a b y) := by
  apply ((f.guard (lineGraph t a)).and ((lineGraph t b).guard f)).imp (by decide)
  intro x y h
  exact and_congr h.1.not h.2.not

def compartment (G : Finset ℝ) (a : ℝ) :=
  (G.filter (· < a)).card + (G.filter (· ≤ a)).card

theorem compartment_bound (G : Finset ℝ) (a : ℝ) : compartment G a ≤ 2*G.card := by
  rw [two_mul]
  exact Nat.add_le_add (card_filter_le ..) (card_filter_le ..)

theorem uncut_compartment (hab : a ≤ b) (he : compartment G a = compartment G b)
    (hac : a ≤ c) (hcb : c ≤ b) : Uncut G a c := by
  have hl : G.filter (· < a) ⊆ G.filter (· < b) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_of_lt_of_le (mem_filter.mp h).2 hab⟩
  have hr : G.filter (· ≤ a) ⊆ G.filter (· ≤ b) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 hab⟩
  have hl' := card_le_card hl
  have hr' := card_le_card hr
  unfold compartment at he
  have lef := eq_of_subset_of_card_le hl (by omega)
  have rig := eq_of_subset_of_card_le hr (by omega)
  intro u hu
  constructor
  · rw [sub_neg,sub_neg]
    refine ⟨fun h => ?_,fun h => hac.trans_lt h⟩
    by_contra! hm
    have hv : u ∈ G.filter (· ≤ b) := mem_filter.mpr ⟨hu,hm.trans hcb⟩
    rw [← rig] at hv
    exact h.not_ge (mem_filter.mp hv).2
  rw [sub_pos,sub_pos]
  refine ⟨fun h => h.trans_le hac,fun h => ?_⟩
  have hv : u ∈ G.filter (· < b) := mem_filter.mpr ⟨hu,h.trans_le hcb⟩
  rw [← lef] at hv
  exact (mem_filter.mp hv).2

theorem same_gate (hf : IsHit f x) (hg : IsHit f z)
    (hs : x ∈ clip P t a b) (hz : z ∈ P)
    (gh : ∀ x y, x ≤ y → Uncut G x y → (passes f t a b x ↔ passes f t a b y))
    (he : compartment G x.re = compartment G y.re)
    (hl : x.re ≤ z.re) (hr : z.re ≤ y.re) : z ∈ clip P t a b := by
  have hu := uncut_compartment (hl.trans hr) he hl hr
  exact in_clip.mpr ⟨hz,(passes_iff hg).mp
    ((gh _ _ hl hu).mp ((passes_iff hf).mpr (in_clip.mp hs).2))⟩

def track (P X : Finset ℂ) (d : Bool) := X.filter (IsHit (rail (formula P X) d))

theorem on_track :
    x ∈ track P X d ↔ x ∈ X ∧ IsHit (rail (formula P X) d) x := mem_filter

theorem pick_track (hp : Regular P) (hf : Full P X) (hs : T ⊆ X) :
    ∃ d, T.card ≤ 2*(T ∩ track P X d).card + 2 := by
  let q := formula P X
  have ha (p) (h : p ∈ T) : Corners.eval p q = 0 := eval_formula hf (hs h)
  have hi := hp.sep.mono (coe_subset.mpr (hs.trans hf.sub))
  by_cases hc : q 2 = 0
  · refine ⟨false,?_⟩
    rcases Equation.vertical hc (formula_spec hf).1 hi ha with h|h
    · have hs' : (T.filter fun p => ¬(slopeY q).eval p.re = 0) ⊆ T ∩ track P X false := by
        intro p hp'
        obtain ⟨ht,hn⟩ := mem_filter.mp hp'
        refine mem_inter.mpr ⟨ht,on_track.mpr ⟨hs ht,?_⟩⟩
        change IsHit (rail q false) p
        rw [rail,ite_eq_left hc]
        exact (simple hc).mpr ⟨hn,ha _ ht⟩
      have := card_le_card hs'
      have := card_filter_add_card_filter_not (s := T) (fun p => (slopeY q).eval p.re = 0)
      omega
    omega
  have hu : T ⊆ (T ∩ track P X true) ∪ (T ∩ track P X false) := by
    intro p h
    rcases both hc (ha p h) with hu|hu
    · apply mem_union_left _
      exact mem_inter.mpr ⟨h,on_track.mpr ⟨hs h,(show IsHit (rail q true) p by simpa [rail,hc] using hu)⟩⟩
    apply mem_union_right _
    exact mem_inter.mpr ⟨h,on_track.mpr ⟨hs h,(show IsHit (rail q false) p by simpa [rail,hc] using hu)⟩⟩
  have h := (card_le_card hu).trans (card_union_le ..)
  rcases le_total (T ∩ track P X true).card (T ∩ track P X false).card with he|he
  · exact ⟨false,by omega⟩
  exact ⟨true,by omega⟩

def position (T : Finset ℂ) (x : ℂ) := Grid.rank (T.image re) x.re

theorem position_strict (hx : x ∈ T) (hl : x.re < y.re) : position T x < position T y :=
  Grid.rank_strict (mem_image_of_mem _ hx) hl

theorem position_mono (T : Finset ℂ) (hl : x.re ≤ y.re) : position T x ≤ position T y :=
  Grid.rank_mono _ hl

theorem position_inj (P X : Finset ℂ) (d : Bool) :
    Set.InjOn (position (track P X d)) ↑(track P X d) := by
  intro x hx y hy he
  exact hit_unique (on_track.mp hx).2 (on_track.mp hy).2
    (Grid.rank_inj _ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)

theorem position_span
    (hh : ∀ z ∈ T, x.re ≤ z.re → z.re ≤ y.re → z ∈ A) :
    position T y ≤ position T x + A.card := by
  have hu : ((T.image re).filter (· < y.re)) ⊆
      ((T.image re).filter (· < x.re)) ∪ A.image re := by
    intro w hw
    obtain ⟨hw,hl⟩ := mem_filter.mp hw
    rcases lt_or_ge w x.re with hr|hr
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hr⟩)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact mem_union_right _ (mem_image_of_mem _ (hh _ hz hr hl.le))
  exact ((card_le_card hu).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (card_image_le (s:=A) (f:=re)) _)

def sector (T : Finset ℂ) (k : ℕ) (x : ℂ) := position T x / k

theorem sector_mono (T : Finset ℂ) (k : ℕ) (hl : x.re ≤ y.re) :
    sector T k x ≤ sector T k y := Nat.div_le_div_right (position_mono T hl)

theorem sector_size (hk : 0 < k) (hs : T ⊆ track P X d)
    (hm : ∀ x ∈ T, sector (track P X d) k x = i) : T.card ≤ k := by
  let R := track P X d
  have hu : Set.MapsTo (position R) ↑T ↑(Ico (i*k) ((i+1)*k)) := by
    intro x hx
    have hh : position R x / k = i := hm _ hx
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hk).mp hh.ge,
      (Nat.div_lt_iff_lt_mul hk).mp (by omega)⟩
  have hp := card_le_card_of_injOn (position R) hu
    ((position_inj P X d).mono (coe_subset.mpr hs))
  rw [Nat.card_Ico,add_mul,one_mul] at hp
  omega

theorem fiber_count {α β : Type*} [DecidableEq β] {W : Finset α} {D : Finset β} {g : α → β}
    (hg : Set.MapsTo g ↑W ↑D)
    (hr : ∀ i ∈ D, (W.filter fun x => g x = i).card ≤ k) :
    W.card ≤ D.card * k := by
  rw [card_eq_sum_card_fiberwise hg]
  exact le_trans (sum_le_sum hr) (by simp)

theorem sector_count (hk : 0 < k)
    (hh : ∀ x ∈ T, ∀ y ∈ T, x.re ≤ y.re →
      ∀ z ∈ A, x.re ≤ z.re → z.re ≤ y.re → z ∈ B) :
    (T.image (sector A k)).card ≤ B.card/k + 2 := by
  rcases T.eq_empty_or_nonempty with he|ht
  · simp [he]
  obtain ⟨x,hx,hmin⟩ := T.exists_min_image re ht
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image re ht
  have hs : T.image (sector A k) ⊆ Icc (sector A k x) (sector A k y) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨sector_mono A k (hmin z hz),sector_mono A k (hmax z hz)⟩
  apply (card_le_card hs).trans
  rw [Nat.card_Icc]
  have hw := position_span (hh _ hx _ hy (hmin y hy))
  have ha : position A x < (position A x / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  have hb : B.card < (B.card / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  have hc : position A y/k < position A x/k + B.card/k + 2 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [add_mul,add_mul]
    rw [add_mul,one_mul] at ha hb
    omega
  unfold sector
  exact Nat.sub_le_iff_le_add.mpr ((Nat.succ_le_of_lt hc).trans_eq (by ac_rfl))

theorem rail_count (hf : Full P X) (hk : 0 < k)
    (hs : T ⊆ track P X d) (hc : T ⊆ clip P t a b) :
    (T.image (sector (track P X d) k)).card ≤ 157*((clip P t a b).card / k + 2) := by
  let f := rail (formula P X) d
  obtain ⟨G,hg,gh⟩ := guard_passes f t a b
  let C (i : ℕ) := T.filter fun x => compartment G x.re = i
  let F (i : ℕ) := (C i).image (sector (track P X d) k)
  have hu : T.image (sector (track P X d) k) ⊆ (range 157).biUnion F := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    refine mem_biUnion.mpr ⟨compartment G x.re,mem_range.mpr ?_,
      mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩ : x ∈ C _)⟩
    have := compartment_bound G x.re
    omega
  have hsize (i) (_ : i ∈ range 157) : (F i).card ≤ (clip P t a b).card/k + 2 := by
    apply sector_count hk
    intro x hx y hy hxy z hz hl hr
    obtain ⟨hx,h₀⟩ := mem_filter.mp hx
    have h₁ := (mem_filter.mp hy).2
    exact same_gate (on_track.mp (hs hx)).2 (on_track.mp hz).2 (hc hx)
      (hf.sub (on_track.mp hz).1) gh (h₀.trans h₁.symm) hl hr
  exact le_trans ((card_le_card hu).trans card_biUnion_le)
    (le_trans (sum_le_sum hsize) (by simp))

end Directions.Wiring.Sectors
