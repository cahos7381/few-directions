module

public import Directions.Occupancy.STSegment

/-!
# Charging adjacent segments to the first vertex inside their angle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ST

variable {P : Finset ℂ} {E : Finset Seg} {e f g h : Seg} {p q : ℂ}

def InAngle (e f : Seg) (p : ℂ) : Prop :=
  e.a.re < p.re ∧ val e.l p.re ≤ p.im ∧ p.im ≤ val f.l p.re

structure Wedge (P : Finset ℂ) (E : Finset Seg) (e f : Seg) (p : ℂ) : Prop where
  low : e ∈ E
  high : f ∈ E
  same : e.a = f.a
  lt : e.l.re < f.l.re
  consec : ∀ g ∈ E, e.a = g.a → e.l.re < g.l.re → f.l.re ≤ g.l.re
  point : p ∈ P
  inside : InAngle e f p
  first : ∀ q ∈ P, InAngle e f q → p.re ≤ q.re
  below : p.re ≤ e.b.re
  above : p.re ≤ f.b.re

def Paired (E : Finset Seg) (e : Seg) : Prop :=
  ∃ f ∈ E, e.a = f.a ∧ e.l.re < f.l.re

theorem find_wedge (hp : ∀ g ∈ E, Proper P g) (he : e ∈ E) (ha : Paired E e) :
    ∃ f p, Wedge P E e f p := by
  classical
  let U := E.filter fun f => e.a = f.a ∧ e.l.re < f.l.re
  have hn : U.Nonempty := by
    obtain ⟨f,hf,h⟩ := ha
    exact ⟨f,mem_filter.mpr ⟨hf,h⟩⟩
  obtain ⟨f,hf,ht⟩ := exists_min_image U (fun g => g.l.re) hn
  obtain ⟨hf,hs,hl⟩ := mem_filter.mp hf
  have h₁ := hp _ he
  have h₂ := hp _ hf
  have hr := @rise _ _ _ h₁.start (hs.symm ▸ h₂.start) hl
  have he' : InAngle e f e.b := ⟨h₁.lt,h₁.stop.le,h₁.stop.ge.trans (hr h₁.lt).le⟩
  have hx : e.a.re < f.b.re := hs.symm ▸ h₂.lt
  have hf' : InAngle e f f.b := ⟨hx,(hr hx).le.trans h₂.stop.le,h₂.stop.ge⟩
  let T := P.filter (InAngle e f)
  have he'' : e.b ∈ T := mem_filter.mpr ⟨h₁.right,he'⟩
  obtain ⟨p,hp',hm⟩ := exists_min_image T Complex.re ⟨e.b,he''⟩
  obtain ⟨hp',hi⟩ := mem_filter.mp hp'
  exact ⟨f,p,he,hf,hs,hl,fun g hg h₁ h₂ => ht g (mem_filter.mpr ⟨hg,h₁,h₂⟩),hp',hi,
    fun q hq hq' => hm _ (mem_filter.mpr ⟨hq,hq'⟩),hm _ he'',
    hm _ (mem_filter.mpr ⟨h₂.right,hf'⟩)⟩


def Clear (E : Finset Seg) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ Across e f

def tag (e : Seg) (p : ℂ) : Bool := decide (val e.l p.re = p.im)

namespace Wedge

theorem over (a : Wedge P E e f p) (b : Wedge P E g h p)
    (hp : ∀ e ∈ E, Proper P e) (ht : tag e p = tag g p) :
    val e.l p.re < val h.l p.re := by
  rcases lt_or_eq_of_le a.inside.2.1 with h₁|h₁
  · exact h₁.trans_le b.inside.2.2
  have hg : val g.l p.re = p.im := by simpa [tag,h₁] using ht.symm
  rw [h₁,←hg]
  exact rise (hp _ b.low).start (b.same.symm ▸ (hp _ b.high).start) b.lt b.inside.1

theorem ordered (a : Wedge P E e f p) (b : Wedge P E g h p)
    (hp : ∀ e ∈ E, Proper P e) (hc : Clear E) (ht : tag e p = tag g p)
    (hx : e.a.re ≤ g.a.re) : e.a = g.a := by
  have hl : val e.l g.a.re ≤ g.a.im := by
    by_contra! hw
    have hh : val h.l g.a.re = g.a.im := b.same.symm ▸ (hp _ b.high).start
    exact hc _ b.high _ a.low (across_of_reverse
      (by rw [b.same]) b.above hx a.below b.inside.1 (hh.trans_lt hw) (a.over b hp ht))
  have hu : g.a.im ≤ val f.l g.a.re := by
    by_contra! hw
    have hh : val g.l g.a.re = g.a.im := (hp _ b.low).start
    exact hc _ a.high _ b.low (across_of_reverse
      (by rwa [←a.same]) a.above le_rfl b.below b.inside.1 (hw.trans_eq hh.symm)
      (b.over a hp ht.symm))
  rcases hx.eq_or_lt with hx|hx
  · have hu' : val f.l e.a.re = e.a.im := a.same.symm ▸ (hp _ a.high).start
    rw [←hx,hu'] at hu
    have hl' : val e.l e.a.re = e.a.im := (hp _ a.low).start
    rw [←hx,hl'] at hl
    exact Complex.ext hx (le_antisymm hl hu)
  exact False.elim (b.inside.1.not_ge (a.first _ (hp _ b.low).left ⟨hx,hl,hu⟩))

theorem no_between (a : Wedge P E e f p) (b : Wedge P E g h p)
    (hp : ∀ e ∈ E, Proper P e) (ht : tag e p = tag g p) (hs : e.a = g.a) :
    g.l.re ≤ e.l.re := by
  by_contra! hd
  have h₁ : Hit f.l e.a := a.same.symm ▸ (hp _ a.high).start
  have h₂ : Hit g.l e.a := hs.symm ▸ (hp _ b.low).start
  have hu := b.over a hp ht.symm
  rcases (a.consec _ b.low hs hd).eq_or_lt with he|he
  · rw [slope_ext h₁ h₂ he] at hu
    exact lt_irrefl _ hu
  exact (rise h₁ h₂ he a.inside.1).not_ge hu.le

theorem unique (a : Wedge P E e f p) (b : Wedge P E g h p)
    (hp : ∀ e ∈ E, Proper P e) (hc : Clear E) (ht : tag e p = tag g p) : e = g := by
  have hs : e.a = g.a := (le_total e.a.re g.a.re).elim
    (a.ordered b hp hc ht) (fun h => (b.ordered a hp hc ht.symm h).symm)
  exact (hp _ a.low).unique (hp _ b.low) hs (le_antisymm
    (b.no_between a hp ht.symm hs.symm) (a.no_between b hp ht hs))

end Wedge


theorem paired_bound (hp : ∀ e ∈ E, Proper P e) (hc : Clear E) (U : Finset Seg)
    (hs : U ⊆ E) (hu : ∀ e ∈ U, Paired E e) : U.card ≤ 2*P.card := by
  classical
  choose! f p h using fun e he => find_wedge hp (hs (show e ∈ U from he)) (hu _ he)
  let t := fun e => (p e,tag e (p e))
  have hm : U.image t ⊆ P ×ˢ (univ : Finset Bool) := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact mem_product.mpr ⟨(h e he).point,mem_univ _⟩
  have hi : Set.InjOn t ↑U := by
    intro e he g hg ha
    have ha' : p e = p g := congrArg Prod.fst ha
    have hb : tag e (p e) = tag g (p g) := congrArg Prod.snd ha
    rw [ha'] at hb
    exact (ha' ▸ h e he : Wedge P E e (f e) (p g)).unique (h g hg) hp hc hb
  simpa [card_image_of_injOn hi,mul_comm] using card_le_card hm

/-- Draw only edges joining consecutive points along their lines.
A crossing-free subset has at most three edges per vertex on average. -/
theorem linear (hp : ∀ e ∈ E, Proper P e) (hc : Clear E) : E.card ≤ 3*P.card := by
  classical
  let U := E.filter (Paired E)
  let V := E.filter fun e => ¬ Paired E e
  have hu := paired_bound hp hc U (filter_subset ..) (fun _ he => (mem_filter.mp he).2)
  have hi : Set.InjOn Seg.a ↑V := by
    intro e he f hf ha
    obtain ⟨he,hne⟩ := mem_filter.mp he
    obtain ⟨hf,hnf⟩ := mem_filter.mp hf
    refine (hp _ he).unique (hp _ hf) ha (le_antisymm ?_ ?_)
    · exact le_of_not_gt fun h => hnf ⟨e,he,ha.symm,h⟩
    exact le_of_not_gt fun h => hne ⟨f,hf,ha,h⟩
  have hv : V.image Seg.a ⊆ P := by
    intro p h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (hp _ (mem_filter.mp he).1).left
  have hh := card_le_card hv
  rw [card_image_of_injOn hi] at hh
  have : U.card+V.card = E.card := card_filter_add_card_filter_not ..
  omega

end ST

end Directions
