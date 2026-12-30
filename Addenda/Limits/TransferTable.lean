module

public import Addenda.Limits.TransferRatios

/-!
# A finite table determines every normalized labeled model
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Transfer

open scoped Classical
open Filter Gauge Parcel Atlas Scale
variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {w g : ℕ → ι → ℂ}
  {i j k l o : ι} {t : ℕ → ℂ}
variable (e : Ultra ≃+* ℂ)

def pool (ι : Type) [Fintype ι] := ⋃ i : ι, ⋃ j : ι, ⋃ k : ι, ⋃ l : ι, ⋃ (_ : k≠l), ratios i j k l

theorem pool_finite (ι : Type) [Fintype ι] : (pool ι).Finite :=
  Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun _ =>
  Set.finite_iUnion fun _ => Set.finite_iUnion fun h => (ratios_finite i j h).1

theorem pool_mem {a : ℂ} (hn : k≠l) (h : a∈ratios i j k l) : a∈pool ι := by
  simp only [pool,Set.mem_iUnion]
  exact ⟨i,j,k,l,hn,h⟩

theorem pool_algebraic {a : ℂ} (h : a∈pool ι) : IsAlgebraic ℚ a := by
  simp only [pool,Set.mem_iUnion] at h
  obtain ⟨i,j,k,l,hn,hh⟩ := h
  exact (ratios_finite i j hn).2 a hh

abbrev ListPair (ι : Type) := (ι → ℂ) × (ι → ℂ)

def models (o i j : ι) : Set (ListPair ι) :=
  {p | sample p.1 p.2 ∧ anchored p.1 p.2 o i j}

def table (p : ListPair ι) (i j k l : ι) (a : ↥(pool ι)) :=
  k≠l ∧ ratio p.1 p.2 i j k l a

theorem table_inj (o i j : ι) : Set.InjOn table (models o i j) := by
  rintro ⟨x,y⟩ ⟨hp,ha⟩ ⟨u,v⟩ ⟨_,hb⟩ he
  have hr (r s k l : ι) (hn : k≠l) (a : ℂ) (h : ratio x y r s k l a) :
      ratio u v r s k l a := by
    have he' : a∈pool ι := pool_mem (i:=r) (j:=s) hn ⟨x,y,hp,h⟩
    have ht : table (x,y) r s k l ⟨a,he'⟩ := ⟨hn,h⟩
    rw [he] at ht
    exact ht.2
  obtain ⟨rfl,rfl⟩ := jamison_ratios_unique hp ha hb hr
  rfl

theorem models_finite (o i j : ι) : (models o i j).Finite := by
  let _ := (pool_finite ι).fintype
  exact Set.Finite.of_injOn (Set.mapsTo_univ table _) (table_inj o i j) Set.finite_univ

theorem carry_models {p : ℕ → ListPair ι} (h : ∀ n, p n∈models o i j) :
    (carry e (fun n => (p n).1),carry e (fun n => (p n).2))∈models o i j :=
  ⟨carry_sample e (fun n => (h n).1),carry_anchor e (fun n => (h n).2)⟩

end Transfer

end Directions
