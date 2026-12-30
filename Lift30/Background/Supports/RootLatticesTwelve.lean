module

public import Lift30.Background.Supports.RootLatticesMatching

/-!
# The twelve kernels in dimension four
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
theorem Tiling.presentation4 (f : Tiling L) :
    ∃ (u : Index4) (g : W4 →+ (Grid 4 ⧸ L)), ∀ i, marks L i=g (weigh4 u i) := by
  rcases f.matching with ⟨⟨a,ha⟩,⟨b,hb⟩⟩|⟨⟨a,ha⟩,⟨b,hb⟩⟩|⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · obtain ⟨g,hx,hy⟩ := give_pair (f.five 0) (f.five 2)
    refine ⟨(0,a,b),g,?_⟩
    intro i
    fin_cases i <;> simp [weigh4,twos_map,hx,hy,ha,hb]
  · obtain ⟨g,hx,hy⟩ := give_pair (f.five 0) (f.five 1)
    refine ⟨(1,a,b),g,?_⟩
    intro i
    fin_cases i <;> simp [weigh4,twos_map,hx,hy,ha,hb]
  obtain ⟨g,hx,hy⟩ := give_pair (f.five 0) (f.five 1)
  refine ⟨(2,a,b),g,?_⟩
  intro i
  fin_cases i <;> simp [weigh4,twos_map,hx,hy,ha,hb]

theorem tiling4 : Tiling L ↔ ∃ u : Index4, L=lattice (weigh4 u) := by
  constructor
  · intro h
    obtain ⟨u,g,hg⟩ := h.presentation4
    exact ⟨_,(h.express (by decide) (weigh4 u) (by simp [W4,ZMod.card]) g hg).1⟩
  rintro ⟨u,rfl⟩
  exact builds (by decide) (weigh4 u) (by simp [W4,ZMod.card]) (by
    rw [check4,Fintype.card_prod,ZMod.card])

def relations4 (u : Index4) := (univ : Finset (Fin 4 × Fin 4 × Bool)).filter fun t =>
  weigh4 u t.1=(if t.2.2 then 2 else (3:ℕ)) • weigh4 u t.2.1

theorem signatures4 : (univ.image relations4).card=12 := by decide +kernel

theorem lattice4_inj : Function.Injective (fun x => lattice (weigh4 x)) := by
  have h : ∀ x : W4, x+x=0 → x=0 := by decide +kernel
  have hi : Function.Injective relations4 := by
    rw [←Set.injOn_univ,←coe_univ,←card_image_iff,signatures4]
    simp [Index4]
  intro a b he
  apply hi
  ext t
  rw [relations4,relations4,mem_filter,mem_filter,
    read_probe _ _ h (show lattice (weigh4 a)=lattice (weigh4 b) from he)]

end Shell

end Directions
