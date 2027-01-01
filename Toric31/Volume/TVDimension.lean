/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVHomogeneous

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

abbrev Space (d : ℕ) := ℚ × (Fin d → ℚ)

def embed (d : ℕ) : Grid d →+ Space d where
  toFun x := (0,fun j => (x j : ℚ))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem embed_inj (d : ℕ) : Function.Injective (embed d) := by
  intro x y hxy
  funext j
  have h : (x j:ℚ)=(y j:ℚ) := congrArg (fun z : Space d => z.2 j) hxy
  exact_mod_cast h

def base (d : ℕ) : Space d := (1,0)

def raised (B : Finset (Grid d)) := B.image (embed d) + {base d}

theorem raised_card (B : Finset (Grid d)) : (raised B).card=B.card := by
  rw [raised,card_add_singleton,card_image_of_injective _ (embed_inj d)]

theorem raised_sum (B : Finset (Grid d)) (n : ℕ) :
    (n • raised B).card=(n • B).card := by
  rw [raised,nsmul_add,nsmul_singleton,card_add_singleton,←image_nsmul,
    card_image_of_injective _ (embed_inj d)]

theorem first (x : Space d) (hx : x∈raised B) :
    LinearMap.fst ℚ ℚ (Fin d → ℚ) x = 1 := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  rw [mem_singleton.mp hz]
  simp [embed,base]

theorem decompose (x : Space d) :
    x = x.1 • base d + ∑ j,x.2 j • embed d (unit j) := by
  ext i
  · simp [base,embed,Prod.fst_sum]
  simp [base,embed,Prod.snd_sum,unit,Pi.single_apply]

theorem full (h₀ : 0∈B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤) :
    Submodule.span ℚ (raised B : Set (Space d))=⊤ := by
  let U := Submodule.span ℚ (raised B : Set (Space d))
  have hm (y : Grid d) (hy : y∈B) : embed d y + base d ∈ U :=
    Submodule.subset_span (Finset.add_mem_add (mem_image_of_mem _ hy) (mem_singleton_self _))
  have he : base d ∈ U := by simpa using hm 0 h₀
  have hall (y : Grid d) : embed d y ∈ U := by
    have hy : y∈AddSubgroup.closure (B : Set (Grid d)) := by rw [hgen];trivial
    induction hy using AddSubgroup.closure_induction with
    | mem z hz => simpa using U.sub_mem (hm z hz) he
    | zero => rw [map_zero];exact U.zero_mem
    | add z w _ _ hz hw => rw [map_add];exact U.add_mem hz hw
    | neg z _ hz => rw [map_neg];exact U.neg_mem hz
  apply top_unique
  intro x _
  rw [decompose x]
  exact U.add_mem (U.smul_mem _ he) (U.sum_mem fun j _ => U.smul_mem _ (hall _))

theorem freiman (h₀ : 0∈B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤) (n : ℕ) :
    (n+1+d).choose d + (B.card-d-1)*(n+d).choose d ≤ ((n+1) • B).card := by
  have hd : finrank ℚ (Space d)=d+1 := by
    unfold Space
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin,add_comm]
  rw [←raised_sum B (n+1),←raised_card B]
  have h := homogeneous hd first (full h₀ hgen) n
  have he : (fun a b : Space d => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Space d)) := Subsingleton.elim _ _
  rw [he] at h
  exact h

end Toric.Volume

end ComplexGap


end Directions.Critical
