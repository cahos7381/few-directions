module

public import Directions.Conic.WireExtract

/-!
# Long paths with recurrence, a single branch, and filled local strips
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {α β : ℝ}


/-- A path at a chosen start. Positions 7 through r+6 are used as first endpoints. -/
structure Path (P : Finset ℂ) (r : ℕ) where
  p : ℂ
  s : ℕ
  X : Finset ℂ
  f : Branch
  c : ℝ
  tie : Tied P s p X
  intact : Intact P s (r+16) p
  runs : Runs (route P s p) (r+15)
  follow : Follows P X (route P s p) (r+15) f
  law : Law (route P s p) (r+14) c

namespace Path
variable (A₀ : Path P r)

def Q := route P A₀.s A₀.p
def ends (i : ℕ) := (A₀.Q (i+7),A₀.Q (i+8))
def time (i : ℕ) := A₀.s+i+8

theorem full : Full P A₀.X := A₀.tie.full
theorem root : A₀.p∈A₀.X := A₀.tie.root
theorem valid : A₀.p∈P := A₀.full.sub A₀.root

theorem distinct (hP : Regular P) : Distinct A₀.X A₀.Q (r+15) :=
  hP.distinct A₀.intact.whole A₀.tie (by omega)

theorem central (hP : Regular P) (hi : i<r) : Edge P (A₀.time i) A₀.p (A₀.ends i).1 := by
  have he := (hP.routing A₀.intact.whole A₀.tie (show i+7<r+16 by omega)).2
  rw [show A₀.s+(i+7)+1=A₀.time i by unfold time;omega] at he
  exact he

theorem strip (hP : Regular P) (hi : i<r) :
    ∃ rev, Strip P A₀.X (beam P (A₀.time i+8) rev) (win A₀.Q i) := by
  have ht := hP.interval A₀.intact.whole (show i<r+16 by omega) A₀.tie
  rw [Q,route_add,show A₀.time i+8=A₀.s+i+16 by unfold time;omega]
  exact hP.strip (A₀.intact.window (by omega)) ht

theorem clean (a b : ℝ) :
    ((range r).filter fun i => ¬Clear (proj a b ∘ win A₀.Q i)).card≤21 := by
  have hf : Rec (dif (proj a b ∘ A₀.Q)) A₀.c (r+14) := A₀.law a b
  rcases A₀.runs with h|h
  · exact clear_many hf (A₀.law 1 0) (fun j hj => by
      simpa [dif,proj] using sub_pos.mpr (h j (j+1) (by omega) (by omega)))
  exact clear_many hf (A₀.law (-1) 0) (fun j hj => by
    simpa [dif,proj] using sub_pos.mpr (h j (j+1) (by omega) (by omega)))

theorem identify (B : Path P r) (hP : Regular P) (hi : i<r) (hj : j<r)
    (he : A₀.ends i=B.ends j) (hu : B.c≤A₀.c)
    (hs : Strip P B.X (proj α β) (win B.Q j)) (hc : Clear (proj α β ∘ win A₀.Q i)) :
    A₀.X=B.X := by
  have hd := (A₀.distinct hP).shift (by omega : i+15≤r+15)
  exact hs.identify hP.gen A₀.full B.full hd.mem hd.sep hc
    (A₀.law.restrict (by omega : i+14≤r+14) α β)
    (B.law.restrict (by omega : j+14≤r+14) α β) hu
    (congrArg Prod.fst he) (congrArg Prod.snd he)

end Path

namespace Regular
variable (hP : Regular P)
include hP

theorem select_path (h : Intact P s (34*r) p) (ht : Tied P s p X) (hr : 16≤r) :
    ∃ a : Path P r, a.p=p ∧ a.X=X ∧ s≤a.s ∧ a.s+r≤s+34*r := by
  have hd := hP.distinct h.whole ht (show 34*r-1<34*r by omega)
  have he (i) (hi : i≤34*r-1) := (hP.routing h.whole ht (show i<34*r by omega)).2
  have ho : Sorted (slope p ∘ route P s p) (34*r-1) :=
    fun i j hij hj => (he i (by omega)).tick_lt (he j hj) (by omega)
  obtain ⟨u,hu,hf,f,hf'⟩ := hP.extract ht.full ht.root hd (fun i hi => (he _ hi).ne.symm)
    ho (by omega : 2≤r+15) (by omega)
  rw [route_add] at hf hf'
  have ha := hP.interval h.whole (by omega : u<34*r) ht
  have hi := h.window (by omega : u+(r+16)≤34*r)
  have hs := hP.sliding hi.whole ha (by omega : r+15<r+16)
  have hX := ht.full
  have hg := hP.gen.mono hX.sub
  have hc := hs.chord hg hX.conic (by have := hd.size;omega)
  obtain ⟨α,hα⟩ := hc.law (n:=r+14) hg hs.toDistinct (by omega)
  exact ⟨⟨p,s+u,X,f,α,ha,hi,hf,hf',hα⟩,rfl,rfl,Nat.le_add_right _ _,by dsimp;omega⟩

end Regular

end Wiring

end Directions
