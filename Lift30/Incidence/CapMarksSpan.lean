/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Conic.LoomSlabs

/-!
# Marking projection intervals without ambient general position

Straight and singular loci are allowed in this local estimate. Distinct
coordinates and injectivity of the clipping projection suffice.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift.CapMarks

open Wiring Wiring.Sectors Observers Sweep Sweep.Equation
variable {P X T : Finset ℂ} {a b r t : ℝ} {k i : ℕ} {d : Bool}

theorem wrap_exists (hp : Set.InjOn re ↑P) (hf : Full P X) (hs : T ⊆ X)
    (hr : Set.InjOn (level r) ↑P) (ht : 16 < T.card)
    (hfill : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ P,
      level r x ≤ level r z → level r z ≤ level r y → z ∈ X) :
    ∃ x ∈ T, ∃ y ∈ T, Wrap P X x y := by
  have hi := hp.mono (coe_subset.mpr (hs.trans hf.sub))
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

theorem pick_track (hp : Set.InjOn re ↑P) (hf : Full P X) (hs : T ⊆ X) :
    ∃ d, T.card ≤ 2*(T ∩ track P X d).card + 2 := by
  let q := formula P X
  have ha (p) (h : p ∈ T) : Corners.eval p q = 0 := eval_formula hf (hs h)
  have hi := hp.mono (coe_subset.mpr (hs.trans hf.sub))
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

theorem unmarked_sector (hp : Set.InjOn re ↑P) (hf : Full P X) (ht : T ⊆ track P X d)
    (hc : T ⊆ clip P t a b) (hl : clip P t a b ⊆ X) (hr : Set.InjOn (level t) ↑P)
    (hd : Disjoint T (marks P X k))
    (hs : ∀ x ∈ T, sector (track P X d) k x = i) : T.card ≤ 16 := by
  by_contra! hn
  obtain ⟨x,hx,y,hy,hw⟩ :=
    wrap_exists hp hf (show T ⊆ X from fun _ h => hl (hc h)) hr hn (by
      intro x hx y hy z hz h₀ h₁
      exact hl (in_clip.mpr ⟨hz,(in_clip.mp (hc hx)).2.1.trans h₀,
        h₁.trans (in_clip.mp (hc hy)).2.2⟩))
  exact disjoint_left.mp hd hx (in_marks.mpr ⟨d,y,
    in_stroke.mpr ⟨ht hx,ht hy,hw,(hs x hx).trans (hs y hy).symm⟩⟩)

theorem unmarked_clip (hp : Set.InjOn re ↑P) (hf : Full P X) (hk : 0 < k)
    (hl : clip P t a b ⊆ X) (hr : Set.InjOn (level t) ↑P) :
    (clip P t a b \ marks P X k).card ≤ 5024*((clip P t a b).card / k + 2) + 2 := by
  let W := clip P t a b \ marks P X k
  have hw : W ⊆ clip P t a b := sdiff_subset
  obtain ⟨d,hd⟩ := pick_track hp hf (hw.trans hl)
  let T := W ∩ track P X d
  have ht : T ⊆ track P X d := inter_subset_right
  have hc : T ⊆ clip P t a b := inter_subset_left.trans hw
  let g := sector (track P X d) k
  have hh (i) (_ : i ∈ T.image g) : (T.filter fun x => g x = i).card ≤ 16 := by
    have hs : T.filter (fun x => g x = i) ⊆ T := filter_subset ..
    apply unmarked_sector hp hf (hs.trans ht) (hs.trans hc) hl hr _ (i:=i)
      (fun _ h => (mem_filter.mp h).2)
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp (hs h)).1).2
  have h₀ := fiber_count (g:=g) (W:=T) (fun x h => mem_image_of_mem _ h) hh
  have h₁ := rail_count hf hk ht hc
  change W.card ≤ 2*T.card+2 at hd
  change (T.image g).card ≤ _ at h₁
  change W.card ≤ _
  omega

theorem unmarked_span_of_sep (hp : Set.InjOn re ↑P) (hf : Full P X) (hk : 0 < k)
    (hi : Set.InjOn (level t) ↑P) (hs : Span P T t) :
    k * (T \ marks P X (5024*k)).card ≤ T.card + 10051*k*(T \ X).card + 10050*k := by
  suffices ∀ j : ℕ, ∀ V, (V \ X).card ≤ j → Span P V t →
      k * (V \ marks P X (5024*k)).card ≤ V.card + 10051*k*(V \ X).card + 10050*k from
    this _ _ le_rfl hs
  intro j
  induction j with
  | zero =>
    intro V hv hs
    rcases V.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,b,rfl⟩ := span_clip hs h
    have hv' : clip P t a b ⊆ X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hu := unmarked_clip hp hf (by positivity : 0 < 5024*k) hv' hi
    have hh := Nat.div_mul_le_self (clip P t a b).card (5024*k)
    rw [show (clip P t a b \ X).card = 0 by omega]
    linarith only [hh,Nat.mul_le_mul_left k hu,Nat.zero_le k]
  | succ j ih =>
    intro V hv hs
    by_cases h : (V \ X).card ≤ j
    · exact ih _ h hs
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (V \ X).card by omega)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨A,B,hA,hB,hd,ha,hb,hu⟩ := split_span hs hi hz
    have he := (split_count hd ha hb hu X).2 hz'
    have he' := (split_count hd ha hb hu (marks P X (5024*k))).1
    have he'' := (split_count hd ha hb hu ∅).2 (notMem_empty _)
    simp only [sdiff_empty] at he''
    have h₁ := ih A (by omega) hA
    have h₂ := ih B (by omega) hB
    rw [he,he'']
    linarith only [h₁,h₂,Nat.mul_le_mul_left k he',Nat.zero_le k]

theorem unmarked_span (hp : Set.InjOn re ↑P) (hf : Full P X) (_hg : General X) (hk : 0 < k)
    (hi : Set.InjOn (level t) ↑P) (hs : Span P T t) :
    k * (T \ marks P X (5024*k)).card ≤ T.card + 10051*k*(T \ X).card + 10050*k :=
  unmarked_span_of_sep hp hf hk hi hs

end Directions.BandGap.Lift.CapMarks
