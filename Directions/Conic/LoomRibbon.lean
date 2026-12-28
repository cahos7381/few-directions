module

public import Directions.Conic.WireMarked

/-!
An interior mark needs only an interval filled by points of one conic.
It uses no local recurrence or equal-step assumption.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Sweep Sweep.Equation
variable {P X Y A B V U T : Finset ℂ} {x y z : ℂ} {a b c r t : ℝ} {k i j : ℕ} {d : Bool}

def view (r : ℝ) (d : Bool) (x : ℂ) := if d then level r x else -level r x

/-- Three interior points pass to any weaker projection of the same orientation. -/
structure Ribbon (P X : Finset ℂ) (x y : ℂ) (r : ℝ) (d : Bool) : Prop where
  full : Full P X
  src : x ∈ X
  dst : y ∈ X
  span : x.re < y.re
  points : ∃ U ⊆ X, 3 ≤ U.card ∧ ∀ z ∈ U, x.re < z.re ∧ z.re < y.re ∧
    view r d x < view r d z ∧ view r d z < view r d y
  fill : ∀ z ∈ P, view r d x < view r d z → view r d z < view r d y → z ∈ X

def weaker (d : Bool) (r t : ℝ) := if d then r ≤ t else t ≤ r

theorem level_weaken (hr : weaker d r t) (hx : x.re < y.re)
    (he : view t d x < view t d y) : view r d x < view r d y := by
  cases d <;> simp only [weaker,view,Bool.false_eq_true,ite_false,ite_true,level] at hr he ⊢ <;>
    linarith only [he,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx.le)]

theorem Ribbon.identify (hp : Regular P) (h : Ribbon P X x y t d)
    (g : Ribbon P Y x y r d) (hr : weaker d r t) : X = Y := by
  apply h.full.same hp.gen g.full
  obtain ⟨U,hs,ht,hu⟩ := h.points
  have hx : x ∉ U := fun e => (hu x e).1.false
  have hy : y ∉ U := fun e => (hu y e).2.1.false
  have hxy : x ∉ insert y U := by simp [hx,ne_of_apply_ne re h.span.ne]
  have ha : U ⊆ Y := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hu z hz
    exact g.fill z (h.full.sub (hs hz)) (level_weaken hr h₁ h₃) (level_weaken hr h₂ h₄)
  have hs' : insert x (insert y U) ⊆ X ∩ Y :=
    insert_subset (mem_inter.mpr ⟨h.src,g.src⟩)
      (insert_subset (mem_inter.mpr ⟨h.dst,g.dst⟩) (subset_inter hs ha))
  have he := card_le_card hs'
  rw [card_insert_of_notMem hxy,card_insert_of_notMem hy] at he
  omega

theorem Ribbon.unique (hp : Regular P) (h : Ribbon P X x y t d)
    (g : Ribbon P Y x y r d) : X = Y := by
  have hr : weaker d r t ∨ weaker d t r := by
    cases d <;> simp only [weaker,Bool.false_eq_true,ite_false,ite_true] <;> apply le_total
  exact hr.elim (Ribbon.identify hp h g) fun hh => (Ribbon.identify hp g h hh).symm

def Wrap (P X : Finset ℂ) (x y : ℂ) := ∃ d r, Ribbon P X x y r d

theorem wrap_bound (hp : Regular P) (Z : Finset (Finset ℂ)) (x y : ℂ) :
    (Z.filter fun X => Wrap P X x y).card ≤ 2 := by
  let F (d : Bool) := Z.filter fun X => ∃ r, Ribbon P X x y r d
  have hf (d) (_ : d ∈ (univ : Finset Bool)) : (F d).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨_,t,h⟩ := mem_filter.mp hx
    obtain ⟨_,r,g⟩ := mem_filter.mp hy
    exact h.unique hp g
  have hs : (Z.filter fun X => Wrap P X x y) ⊆ univ.biUnion F := by
    intro X hx
    obtain ⟨hx,d,ht⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_filter.mpr ⟨hx,ht⟩⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  apply (sum_le_sum hf).trans_eq
  simp

def Rising (T : Finset ℂ) (r : ℝ) (d : Bool) :=
  ∀ x ∈ T, ∀ y ∈ T, x.re < y.re → view r d x < view r d y

def paths (T : Finset ℂ) (r : ℝ) (d : Bool) (x : ℂ) :=
  T.powerset.filter fun A => Rising A r d ∧ ∀ y ∈ A, y.re < x.re ∧ view r d y < view r d x

def depth (T : Finset ℂ) (r : ℝ) (d : Bool) (x : ℂ) :=
  (paths T r d x).sup card

theorem max_path (T : Finset ℂ) (r : ℝ) (d : Bool) (x : ℂ) :
    ∃ A ∈ paths T r d x, depth T r d x=A.card := by
  apply exists_mem_eq_sup
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Rising]⟩⟩

theorem paths.push (ha : A ∈ paths T r d x) (hx : x ∈ T) :
    insert x A ⊆ T ∧ Rising (insert x A) r d ∧ (insert x A).card = A.card+1 := by
  obtain ⟨hs,hg,hu⟩ := mem_filter.mp ha
  refine ⟨insert_subset hx (mem_powerset.mp hs),?_,
    card_insert_of_notMem fun he => (hu x he).1.false⟩
  intro y hy z hz hyz
  rcases mem_insert.mp hy with rfl|hy₀
  · rcases mem_insert.mp hz with rfl|hz
    · exact hyz.false.elim
    exact (hyz.not_gt (hu z hz).1).elim
  rcases mem_insert.mp hz with rfl|hz
  · exact (hu y hy₀).2
  exact hg _ hy₀ _ hz hyz

theorem depth_increase (hx : x ∈ T) (hs : x.re < y.re)
    (hv : view r d x < view r d y) : depth T r d x < depth T r d y := by
  obtain ⟨A,ha,he⟩ := max_path T r d x
  obtain ⟨h₀,h₁,h₂⟩ := paths.push ha hx
  have hu := (mem_filter.mp ha).2.2
  have hb : insert x A ∈ paths T r d y := by
    refine mem_filter.mpr ⟨mem_powerset.mpr h₀,h₁,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨hs,hv⟩
    exact ⟨(hu z hz).1.trans hs,(hu z hz).2.trans hv⟩
  exact lt_of_lt_of_le (show depth T r d x < (insert x A).card by omega) (le_sup hb)

theorem monotone_five (hx : Set.InjOn re ↑T) (hr : Set.InjOn (level r) ↑T) (ht : 16 < T.card) :
    ∃ d S, S ⊆ T ∧ Rising S r d ∧ 5 ≤ S.card := by
  by_contra hn
  have hb (x) (h : x ∈ T) (d) : depth T r d x < 4 := by
    obtain ⟨A,ha,he⟩ := max_path T r d x
    obtain ⟨h₀,h₁,h₂⟩ := paths.push ha h
    exact lt_of_not_ge fun e => hn ⟨d,insert x A,h₀,h₁,by omega⟩
  let c (x : ℂ) := (depth T r true x,depth T r false x)
  have hc (x y) (hx' : x ∈ T) (hy' : y ∈ T) (h : x.re < y.re) : c x ≠ c y := by
    have hv : level r x ≠ level r y := fun he => h.ne (congrArg _ (hr hx' hy' he))
    rcases lt_or_gt_of_ne hv with he|he
    · exact fun hh => (depth_increase (d:=true) hx' h he).ne (congrArg Prod.fst hh)
    exact fun hh => (depth_increase (d:=false) (r:=r) hx' h
      (by simpa [view] using he)).ne (congrArg Prod.snd hh)
  have hi : Set.InjOn c ↑T := by
    intro x hx' y hy' he
    rcases lt_trichotomy x.re y.re with h|h|h
    · exact (hc x y hx' hy' h he).elim
    · exact hx hx' hy' h
    exact (hc y x hy' hx' h he.symm).elim
  have hm : Set.MapsTo c ↑T ↑(range 4 ×ˢ range 4) :=
    fun _ h => mem_product.mpr ⟨mem_range.mpr (hb _ h true),mem_range.mpr (hb _ h false)⟩
  have he := card_le_card_of_injOn c hm hi
  rw [card_product,card_range] at he
  omega

theorem wrap_exists (hp : Regular P) (hf : Full P X) (hs : T ⊆ X)
    (hr : Set.InjOn (level r) ↑P) (ht : 16 < T.card)
    (hfill : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ P,
      level r x ≤ level r z → level r z ≤ level r y → z ∈ X) :
    ∃ x ∈ T, ∃ y ∈ T, Wrap P X x y := by
  have hi := hp.sep.mono (coe_subset.mpr (hs.trans hf.sub))
  obtain ⟨d,S,hst,hg,hn⟩ :=
    monotone_five hi (hr.mono (coe_subset.mpr (hs.trans hf.sub))) ht
  have he := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image re he
  obtain ⟨y,hy,hmax⟩ := S.exists_max_image re he
  let U := (S.erase x).erase y
  have hu : 3 ≤ U.card := by
    have h₁ := card_erase_of_mem hx
    unfold U
    by_cases h₂ : y ∈ S.erase x
    · rw [card_erase_of_mem h₂];omega
    rw [erase_eq_of_notMem h₂];omega
  have hpair (z) (hz : z ∈ U) :
      x.re < z.re ∧ z.re < y.re ∧ view r d x < view r d z ∧ view r d z < view r d y := by
    obtain ⟨hzy,hzz⟩ := mem_erase.mp hz
    obtain ⟨hzx,hz⟩ := mem_erase.mp hzz
    have ha := lt_of_le_of_ne (hmin z hz) fun e => hzx (hi (hst hz) (hst hx) e.symm)
    have hb := lt_of_le_of_ne (hmax z hz) fun e => hzy (hi (hst hz) (hst hy) e)
    exact ⟨ha,hb,hg _ hx _ hz ha,hg _ hz _ hy hb⟩
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < U.card)
  have hsub : U ⊆ X := ((erase_subset _ _).trans (erase_subset _ _)).trans (hst.trans hs)
  refine ⟨x,hst hx,y,hst hy,d,r,hf,hs (hst hx),hs (hst hy),
    (hpair _ hz).1.trans (hpair _ hz).2.1,⟨U,hsub,hu,hpair⟩,?_⟩
  intro w hw hw₀ hw₁
  cases d
  · simp only [view,Bool.false_eq_true,ite_false,neg_lt_neg_iff] at hw₀ hw₁
    exact hfill y (hst hy) x (hst hx) w hw hw₁.le hw₀.le
  exact hfill x (hst hx) y (hst hy) w hw hw₀.le hw₁.le
end Directions.Wiring.Sectors
