module

public import Directions.NearMinimum.SpreadDiagram

/-!
# Encoding the exact ordered triples and pulling lines back to conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

def encode (D : Finset ℝ) (t : Pattern) : Key := (rank D t.1,rank D t.2.1,rank D t.2.2)

def sight (D : Finset ℝ) (t : Key) :=
  eye (unrank D t.1) (unrank D t.2.1) (unrank D t.2.2)

structure Chart (P : Finset ℂ) (I : Finset ℕ) extends Diagram P I where
  w : ℝ
  μ : ℝ
  inj : Set.InjOn (fun i => (shift w μ (d i).shape).t) ↑I
  reg : ∀ i ∈ I, ∀ p ∈ P, regular μ ((d i).seen p)

theorem Diagram.exists_chart (a : Diagram P I) : ∃ b : Chart P I, b.toDiagram = a := by
  let M := (I ×ˢ P).image fun t => (a.d t.1).seen t.2
  obtain ⟨w,μ,hi,hr⟩ := separate _ a.diff M
  exact ⟨⟨a,w,μ,hi,fun i h p hp =>
    hr _ (mem_image.mpr ⟨(i,p),mem_product.mpr ⟨h,hp⟩,rfl⟩)⟩,rfl⟩

namespace Chart

variable (a : Chart P I)
def row (U : ℕ → Finset ℂ) (i : ℕ) := (U i).image ((a.d i).reads (slopeSet P))
def view (t : Key) := chartPoint a.w a.μ (sight (slopeSet P) t)
def point (i : ℕ) (p : ℂ) := chartPoint a.w a.μ ((a.d i).seen p)
def frame (i : ℕ) := shift a.w a.μ (a.d i).shape

theorem seen_eq (hi : i ∈ I) (hp : p ∈ P) (ho : p ∉ (a.d i).pts) :
    sight (slopeSet P) ((a.d i).reads (slopeSet P) p) = (a.d i).seen p := by
  have h (x : ℂ) (hx : x ∈ P) (hne : p ≠ x) :
      unrank (slopeSet P) (rank (slopeSet P) (slope p x)) = slope p x :=
    (rank_inj (slopeSet P)).leftInvOn_invFunOn
      (mem_image_of_mem chart (code_sub_mem hx hp hne.symm))
  obtain ⟨ha,hb,hc,_⟩ := a.valid i hi
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside ho
  simp only [sight,Tri.reads,h _ ha h₁,h _ hb h₂,h _ hc h₃,Tri.seen]

theorem read_eq (hi : i ∈ I) (hp : p ∈ P) (ho : p ∉ (a.d i).pts) :
    a.view ((a.d i).reads (slopeSet P) p) = a.point i p := by
  rw [view,a.seen_eq hi hp ho,point]

theorem inj_point (hi : i ∈ I) (hx : x ∈ P) (hy : y ∈ P)
    (h₁ : x ∉ (a.d i).pts) (h₂ : y ∉ (a.d i).pts) (he : a.point i x=a.point i y) : x=y :=
  a.unique hi hx hy h₁ h₂
    (congrArg Complex.re (inject_chart (a.reg i hi x hx) (a.reg i hi y hy) he))

theorem line_trace (hi : i ∈ I) (hl : scale a.w a.μ l ≠ 0) :
    ∃ z : Coeff, z ≠ 0 ∧ (∀ p ∈ (a.d i).pts, eval p z = 0) ∧
      ∀ p ∈ P, p ∉ (a.d i).pts → (ST.Hit l (a.point i p) ↔ eval p z = 0) := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := a.valid i hi
  obtain ⟨z,hz,he,hq⟩ := quad_witness (fun h => hab (a.sep ha hb h))
    (a.g.turn_ne ha hb hc hab hac hbc) (preline a.w a.μ l)
  refine ⟨z,hz,?_,?_⟩
  · intro p hp
    simp only [Tri.pts,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact he
    all_goals rw [hq]; simp [quad,turn,det]; left; ring
  intro p hp ho
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside ho
  have h₁' := fun h => h₁ (a.sep hp ha h)
  have h₂' := fun h => h₂ (a.sep hp hb h)
  have h₃' := fun h => h₃ (a.sep hp hc h)
  have hd := (a.good hi hp ho).1
  rw [point,pull (a.reg i hi p hp) hl,hq]
  exact ⟨quad_zero h₁' h₂' h₃' hd,Scene.converse h₁' h₂' h₃' hd⟩

end Chart

end Spread

end Views

end Directions
