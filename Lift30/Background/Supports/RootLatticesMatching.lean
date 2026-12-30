module

public import Lift30.Background.Supports.RootLatticesPair

/-!
# Three matchings and two independent signs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {L : AddSubgroup (Grid 4)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {i j k : Fin 4}
theorem Tiling.remaining (f : Tiling L) {a b c d : Fin 4}
    (h : duet (marks L) a b) (h₁ : c≠a) (h₂ : c≠b)
    (ht : ∀ x, x≠a → x≠b → x≠c → x=d) : duet (marks L) c d := by
  obtain ⟨x,hx,hh⟩ := f.mate c
  have ha : x≠a := by
    intro he
    subst x
    exact h₂ (f.duet_unique (f.flip hh) h)
  have hb : x≠b := by
    intro he
    subst x
    exact h₁ (f.duet_unique (f.flip hh) (f.flip h))
  rwa [ht x ha hb hx.symm] at hh

theorem Tiling.matching (f : Tiling L) :
    (duet (marks L) 0 1 ∧ duet (marks L) 2 3) ∨
    (duet (marks L) 0 2 ∧ duet (marks L) 1 3) ∨
    (duet (marks L) 0 3 ∧ duet (marks L) 1 2) := by
  obtain ⟨j,hj,h⟩ := f.mate 0
  fin_cases j
  · exact (hj rfl).elim
  · exact Or.inl ⟨h,f.remaining h (by decide) (by decide) (by decide)⟩
  · exact Or.inr (Or.inl ⟨h,f.remaining h (by decide) (by decide) (by decide)⟩)
  exact Or.inr (Or.inr ⟨h,f.remaining h (by decide) (by decide) (by decide)⟩)

abbrev W4 := ZMod 5 × ZMod 5
abbrev Index4 := Fin 3 × Bool × Bool
def first4 : W4 := (1,0)
def second4 : W4 := (0,1)

def weigh4 (u : Index4) : Fin 4 → W4 :=
  let x := twiceSign u.2.1 first4
  let y := twiceSign u.2.2 second4
  if u.1=0 then ![first4,x,second4,y] else
  if u.1=1 then ![first4,second4,x,y] else ![first4,second4,y,x]

theorem check4 : ∀ u : Index4, (restricted (values (weigh4 u))).card=25 := by
  decide +kernel

theorem give_pair {x y : K} (hx : 5 • x=0) (hy : 5 • y=0) :
    ∃ g : W4 →+ K, g first4=x ∧ g second4=y := by
  let g := (lineMap x hx).coprod (lineMap y hy)
  refine ⟨g,?_,?_⟩
  · change lineMap x hx 1+lineMap y hy 0=x
    rw [lineMap_one,map_zero,add_zero]
  change lineMap x hx 0+lineMap y hy 1=y
  rw [lineMap_one,map_zero,zero_add]

theorem twos_map (g : W →+ K) (x : W) (b) :
    g (twiceSign b x)=twiceSign b (g x) := by
  cases b <;> simp [twiceSign]

end Shell

end Directions
