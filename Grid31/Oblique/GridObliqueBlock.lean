/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridFull

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Near equality in two translated parameter windows. The argument treats
the second window in reversed order, so that the endpoint test is symmetric. -/

namespace Oblique

theorem count_near {N : ℕ} (hn : 10000 ≤ N) : 64 ≤ count N := by
  have h₀ : level 63 = 1520 := by decide
  have : 63 < count N := lt_count.mpr (by omega)
  omega

theorem near_large {N : ℕ} (hn : 10000 ≤ N) : Large N (2*count N-2) := by
  have hl := count_near hn
  have h₁ : (N:ℤ) < level (count N) := count_le.mp le_rfl
  have h₂ := level_upper (count N)
  have h₃ : 64 ≤ (count N : ℤ) := by omega
  have h₄ : ((2*count N-2 : ℕ):ℤ) = 2*(count N : ℤ)-2 := by omega
  have he : 10*(N:ℤ) < ((2*count N-2 : ℕ):ℤ)^2 := by
    rw [h₄]
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₃) (show 0 ≤ (count N:ℤ) by omega)]
  unfold Large
  exact_mod_cast he

/-- Possible parameters are within the symmetric extremes, and include the top
three slots. Their largest two entries differ by one or two. -/
structure End (N : ℕ) (d : ℤ) where
  top : ℤ
  next : ℤ
  step : top-3 < next ∧ next < top
  max : top ∈ parameters N d
  mid : next ∈ parameters N d
  third : top-3 ∈ parameters N d
  bounds : ∀ t ∈ parameters N d, 1-top ≤ t ∧ t ≤ top
  positive : 1 ≤ next

/-- At most two permissible slots can be absent. -/
structure Near (N : ℕ) (d : ℤ) (U : Finset ℤ) : Prop where
  big : 10000 ≤ N
  inside : U ⊆ parameters N d
  size : 2*count N ≤ U.card+2

variable {N : ℕ} {d e h t : ℤ} {U V : Finset ℤ}

theorem param_pair {j : ℕ} (hj : j ∈ block N d) :
    positive j ∈ parameters N d :=
  mem_image.mpr ⟨(j,true),mem_product.mpr ⟨hj,mem_univ _⟩,rfl⟩

namespace Near

variable (u : Near N d U)
include u

theorem length : 3 ≤ (block N d).card := by
  have h₀ := count_near u.big
  have h₁ := card_le_card u.inside
  rw [parameters_card] at h₁
  have := u.size
  omega

theorem endpoint : Nonempty (End N d) := by
  have hn := u.length
  let j := cut ((N:ℤ)+1-d) - 3
  rw [block,Nat.card_Ico] at hn
  have h₀ : j ∈ block N d := by rw [block,mem_Ico]; dsimp [j]; omega
  have h₁ : j+1 ∈ block N d := by rw [block,mem_Ico]; dsimp [j]; omega
  have h₂ : j+2 ∈ block N d := by rw [block,mem_Ico]; dsimp [j]; omega
  refine ⟨⟨positive (j+2),positive (j+1),?_,param_pair h₂,param_pair h₁,?_,?_,
    positive_ge _⟩⟩
  · rw [positive_two]
    have := positive_succ j
    omega
  · rw [positive_two,add_sub_cancel_right]
    exact param_pair h₀
  rintro s hs
  obtain ⟨⟨k,b⟩,hk,rfl⟩ := mem_image.mp hs
  have hi := (mem_product.mp hk).1
  rw [block,mem_Ico] at hi
  have hl := positive_ge k
  have hu := positive_mono.monotone (show k ≤ j+2 by dsimp [j]; omega)
  cases b <;> simp only [pair,ite_true,ite_false,Bool.false_eq_true] <;> omega

theorem filled {a b : ℤ} (ha : a ∈ parameters N d) (hb : b ∈ parameters N d)
    (hna : a ∉ U) (hnb : b ∉ U) (hne : a ≠ b) :
    (block N d).card = count N ∧ U.card+2 = 2*count N ∧
    ∀ t ∈ parameters N d, t ≠ a → t ≠ b → t ∈ U := by
  have hi := insert_subset ha (insert_subset hb u.inside)
  have h₀ : a ∉ insert b U := by simp [hne,hna]
  have he : (insert a (insert b U)).card = U.card+2 := by
    rw [card_insert_of_notMem h₀,card_insert_of_notMem hnb]
  have h₁ := card_le_card hi
  rw [he,parameters_card] at h₁
  have h₂ := height_block_le N d
  have h₃ := u.size
  refine ⟨by omega,by omega,?_⟩
  have hall := eq_of_subset_of_card_le hi (by rw [he,parameters_card];omega)
  intro s hs hsa hsb
  rw [← hall,mem_insert,mem_insert] at hs
  exact (hs.resolve_left hsa).resolve_left hsb

theorem high (a : End N d) : ∃ t ∈ U, a.top-3 ≤ t := by
  by_contra! h
  have ha : a.top ∉ U := fun ha => by have := h _ ha; omega
  have hb : a.next ∉ U := fun hb => by have := h _ hb; have := a.step; omega
  obtain ⟨_,_,all⟩ := u.filled a.max a.mid ha hb a.step.2.ne'
  have := h _ (all _ a.third (by omega) a.step.1.ne)
  omega

end Near


/-- A reflection followed by a translation exchanges the two parameter sets.
The same formula is its own inverse. -/
def Link (U V : Finset ℤ) (h : ℤ) : Prop := ∀ t ∈ U, 1-(t+h) ∈ V

namespace Near

variable (u : Near N d U) (v : Near N e V)
include u v

theorem compare (a : End N d) (b : End N e) (link : Link U V h) :
    a.top-3+h ≤ b.top := by
  obtain ⟨t,ht,ht'⟩ := u.high a
  have := (b.bounds _ (v.inside (link t ht))).1
  omega

theorem boundary (a : End N d) (b : End N e) (link : Link U V h)
    (he : a.top = b.top) (hh : h = 3) :
    U.card+2 = 2*count N ∧ Placement N (cut (-d)) d ∧ 0 ≤ e := by
  have bound (t : ℤ) (ht : t ∈ U) : t ≤ a.top-3 := by
    have := (b.bounds _ (v.inside (link t ht))).1
    omega
  have h₁ : a.top ∉ U := fun h => by have := bound _ h;omega
  have h₂ : a.next ∉ U := fun h => by have := bound _ h;have := a.step;omega
  obtain ⟨h₀,hs,full⟩ := u.filled a.max a.mid h₁ h₂ a.step.2.ne'
  have hp := placement_of_full (by have := u.big; omega) h₀
  refine ⟨hs,hp,?_⟩
  have hc := count_near u.big
  have hj : 2 ∈ block N d := hp.initial.mpr (by
    rcases hp with ⟨h,_,_⟩|⟨h,_,_⟩ <;> omega)
  have ht : (-3:ℤ) ∈ parameters N d := by
    have hz : 1-positive 2 = -3 := by decide
    rw [← hz]
    exact mirror (param_pair hj)
  have hw := a.positive
  have hr := a.step
  have hv : 1 ∈ parameters N e := v.inside (by
    have : (1:ℤ) = 1-(-3+h) := by omega
    rw [this]
    exact link _ (full _ ht (by omega) (by omega)))
  obtain ⟨y,hy,_,hz⟩ := mem_parameters.mp hv
  norm_num [height] at hz
  omega

theorem match_windows (hh : 3 ≤ h) (uv : Link U V h) (vu : Link V U h) :
    h = 3 ∧ U.card+2 = 2*count N ∧ Placement N 0 d ∧ Placement N 0 e := by
  obtain ⟨a⟩ := u.endpoint
  obtain ⟨b⟩ := v.endpoint
  have h₁ := u.compare v a b uv
  have h₂ := v.compare u b a vu
  have he : a.top = b.top := by omega
  have hf : h = 3 := by omega
  obtain ⟨hc,hp,he'⟩ := u.boundary v a b uv he hf
  obtain ⟨_,hq,hd'⟩ := v.boundary u b a vu he.symm hf
  have hd : cut (-d) = 0 :=
    Nat.eq_zero_of_le_zero (cut_le.mpr (by rw [level_zero];omega))
  have he : cut (-e) = 0 :=
    Nat.eq_zero_of_le_zero (cut_le.mpr (by rw [level_zero];omega))
  rw [hd] at hp
  rw [he] at hq
  exact ⟨hf,hc,hp,hq⟩

end Near

end Oblique

end Directions.Grid
