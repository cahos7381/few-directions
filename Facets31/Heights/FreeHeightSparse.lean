/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightIncidence

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! A separated set of rational numbers with unique nonzero signed
differences. -/

def Sparse (a : ℚ) := a=0 ∨ ∃ n : ℕ, a=3^n

variable {a b c e : ℚ}

theorem Sparse.nonneg (ha : Sparse a) : 0≤a := by
  rcases ha with rfl|⟨n,rfl⟩ <;> positivity

theorem Sparse.separation (ha : Sparse a) (hb : Sparse b) (h : a<b) : 2*a<b := by
  rcases ha with rfl|⟨n,rfl⟩
  · simpa using h
  rcases hb with rfl|⟨m,rfl⟩
  · exact (not_lt_of_ge (by positivity) h).elim
  have hm : n<m := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<3)).lt_iff_lt.mp h
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) (show n+1≤m from hm)
  rw [pow_succ] at hu
  linarith [show 0<(3:ℚ)^n by positivity]

theorem Sparse.ordered (ha : Sparse a) (hb : Sparse b) (hc : Sparse c) (he : Sparse e)
    (h : b<a) (hu : a-b=c-e) : a=c ∧ b=e := by
  have h' : e<c := by linarith
  have hv : a=c := by
    rcases lt_trichotomy a c with h₁|h₁|h₁
    · linarith only [hu,ha.separation hc h₁,he.separation hc h',hb.nonneg]
    · exact h₁
    linarith only [hu,hc.separation ha h₁,hb.separation ha h,he.nonneg]
  exact ⟨hv,by linarith only [hu,hv]⟩

theorem Sparse.equal (ha : Sparse a) (hb : Sparse b) (hc : Sparse c) (he : Sparse e)
    (h : a≠b) (hu : a-b=c-e) : a=c ∧ b=e := by
  rcases h.lt_or_gt with h'|h'
  · exact (hb.ordered ha he hc h' (by linarith only [hu])).symm
  exact ha.ordered hb hc he h' hu

namespace Config

variable {d n r : ℕ} {q : Fin d → ℂ} (P : Config q n r)
  {f : ℂ →+ ℂ} (hf : ∀ i, f (P.site i).1=(weight i:ℂ)) {x y : Point}

include hf

theorem sparse (hx : x∈P.template) : ∃ a : ℚ, Sparse a ∧ f x.1=(a:ℂ) := by
  rcases P.mem_template.mp hx with rfl|rfl|⟨i,rfl⟩
  · exact ⟨0,Or.inl rfl,by simp [first]⟩
  · exact ⟨0,Or.inl rfl,by simp [second]⟩
  exact ⟨_,Or.inr ⟨i.val,rfl⟩,hf i⟩

theorem zero_coord (hx : x∈P.template) (h₀ : f x.1=0) : x=first ∨ x=P.second := by
  rcases P.mem_template.mp hx with rfl|rfl|⟨i,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  have hh := (hf i).symm.trans h₀
  exact ((weight_pos i).ne' (by exact_mod_cast hh)).elim

theorem equal_coord (hx : x∈P.template) (hy : y∈P.template)
    (he : f x.1=f y.1) (hne : x≠y) : f x.1=0 := by
  rcases P.mem_template.mp hx with rfl|rfl|⟨i,rfl⟩
  · exact map_zero f
  · exact map_zero f
  rcases P.mem_template.mp hy with rfl|rfl|⟨j,rfl⟩
  · exact he.trans (map_zero f)
  · exact he.trans (map_zero f)
  have hh := (hf i).symm.trans (he.trans (hf j))
  exact (hne (congrArg P.site (weight_inj (by exact_mod_cast hh)))).elim

theorem identify (hx : x∈P.template) (hy : y∈P.template)
    (he : f x.1=f y.1) (hh : x.2=y.2) : x=y := by
  by_contra hn
  have h₀ := P.equal_coord hf hx hy he hn
  have hs : first.2 ≠ P.second.2 := P.full.toAxes.distinct
  have hu := P.zero_coord hf hx h₀
  have hv := P.zero_coord hf hy (he.symm.trans h₀)
  grind

end Config

end Heights

end Directions.Critical.ComplexGap.Levels.Free
