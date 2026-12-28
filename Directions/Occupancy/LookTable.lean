module

public import Directions.Occupancy.LookRow

/-!
# Two simultaneous point–line incidence representations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners

variable {I : Finset ℕ} {q n : ℕ}

/-- A row carries a set of keys. A pair of rows determines a line on the
shape side, and the common keys lie on the corresponding line on the viewing side. -/
structure Table (I : Finset ℕ) (R : ℕ → Finset Key) (n q : ℕ) where
  pos : ℕ → ℂ
  pos_inj : Set.InjOn pos ↑I
  lines : Finset ℂ
  view : Key → ℂ
  view_inj : ∀ i ∈ I, Set.InjOn view ↑(R i)
  change : ℂ → ℂ
  change_inj : ∀ i ∈ I, Set.InjOn change ↑(lines.filter (fun l => ST.Hit l (pos i)))
  joint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ l ∈ lines,
    ST.Hit l (pos i) ∧ ST.Hit l (pos j) ∧ ∀ t ∈ R i ∩ R j, ST.Hit (change l) (view t)
  two : ∀ l ∈ lines, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ST.Hit l (pos i) ∧ ST.Hit l (pos j)
  size : ∀ i ∈ I, (R i).card ≤ n
  cap : ∀ i ∈ I, ∀ l, ((R i).filter fun t => ST.Hit l (view t)).card ≤ q

def tilt (w : ℝ) (p : ℂ) := -(p.re+w*p.im)

theorem finite_tilt (M : Finset ℂ) : ∃ w, Set.InjOn (tilt w) ↑M := by
  let U := (M ×ˢ M).image fun t => (t.2.re-t.1.re)/(t.1.im-t.2.im)
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset U
  refine ⟨w,?_⟩
  intro x hx y hy he
  unfold tilt at he
  by_cases h : x.im = y.im
  · rw [h] at he
    exact Complex.ext (by linarith) h
  exact False.elim (hw (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
    (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp;linarith)⟩))

def shadow (w : ℝ) (A : Shape) : ℂ := ⟨A.t,A.u+w*A.v⟩

def join (w : ℝ) (A B : Shape) : ℂ :=
  let r := tilt w (line A B)
  ⟨r,r*A.t-(A.u+w*A.v)⟩

theorem first (w : ℝ) (A B : Shape) : ST.Hit (join w A B) (shadow w A) := by
  simp [join,shadow,ST.Hit,ST.val]

theorem second (w : ℝ) (A B : Shape) (ht : A.t ≠ B.t) :
    ST.Hit (join w A B) (shadow w B) := by
  simp only [ST.Hit,ST.val,join,shadow,tilt,line]
  have := sub_ne_zero.mpr ht.symm
  field_simp
  ring


variable {P S : Finset ℂ} {B : ℕ → Finset ℂ}

theorem Scene.table_with_view {R : Finset ℝ} (a : Scene S P R) (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I) (hb : ∀ i ∈ I, B i ⊆ P)
    (hn : ∀ i ∈ I, (B i).card ≤ n) (hc : a.Safe I B q)
    (hg : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p) (L : ℕ) :
    ∃ A : Table I (fun i => a.row (B i) L i) n q, A.view = look R L := by
  let M := I.offDiag.image fun t => line (a.shape t.1) (a.shape t.2)
  obtain ⟨w,hw⟩ := finite_tilt M
  let J := I.offDiag.image fun t => join w (a.shape t.1) (a.shape t.2)
  let change := fun l : ℂ => Function.invFunOn (tilt w) ↑M l.re
  have hch (i j) (hm : (i,j) ∈ I.offDiag) :
      change (join w (a.shape i) (a.shape j)) = line (a.shape i) (a.shape j) :=
    hw.leftInvOn_invFunOn (show line (a.shape i) (a.shape j) ∈ M from
      mem_image.mpr ⟨(i,j),hm,rfl⟩)
  have he (l : ℂ) (hl : l ∈ J) : tilt w (change l) = l.re := by
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp hl
    rw [hch i j hm]
    rfl
  refine ⟨⟨fun i => shadow w (a.shape i),?_,J,look R L,
    fun i h => a.look_inj (hb _ h) (hi _ h) (hg _ h),change,?_,?_,?_,?_,
    fun i h l => a.thin_line hb h (hi i h) hc (hg i h) l L⟩,rfl⟩
  · intro i hm j hn he
    exact ht hm hn (congrArg Complex.re he)
  · intro i _ l hl m hm hd
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    exact ST.slope_ext hl' hm' (by rw [←he l hl,←he m hm,hd])
  · intro i hm j hn hd
    have ha : (i,j) ∈ I.offDiag := mem_offDiag.mpr ⟨hm,hn,hd⟩
    have hh : (a.shape i).t ≠ (a.shape j).t := fun e => hd (ht hm hn e)
    refine ⟨_,mem_image.mpr ⟨(i,j),ha,rfl⟩,first ..,second _ _ _ hh,?_⟩
    intro t h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    rw [hch i j ha]
    exact (a.consistent (hb i hm) (hi i hm) (hg i hm) h₁).line
      (a.consistent (hb j hn) (hi j hn) (hg j hn) h₂) hh
  · intro l hl
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp hl
    obtain ⟨hm,hn,hd⟩ := mem_offDiag.mp hm
    exact ⟨i,hm,j,hn,hd,first ..,second _ _ _ (fun e => hd (ht hm hn e))⟩
  intro i hm
  exact card_image_le.trans ((card_filter_le ..).trans (hn i hm))

theorem Scene.table {R : Finset ℝ} (a : Scene S P R) (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I) (hb : ∀ i ∈ I, B i ⊆ P)
    (hn : ∀ i ∈ I, (B i).card ≤ n) (hc : a.Safe I B q)
    (hg : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p) (L : ℕ) :
    Nonempty (Table I (fun i => a.row (B i) L i) n q) := by
  obtain ⟨A,_⟩ := a.table_with_view hi ht hb hn hc hg L
  exact ⟨A⟩

end Views

end Directions
