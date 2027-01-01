/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedFacts
public import Critical31.Rational.CriticalWindows

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

open IndexedSpokes

variable {w : Window} {f : Image} {t : ℝ} {r : List ℕ} {i j a b : ℕ}
  {v : V} {x y z u v' : ℂ}

def display (r : List ℕ) (f : Image) (i : ℕ) : List V :=
  (List.range' i (r.length-1-i)).flatMap fun k =>
    f (k+1) 0 :: (List.range (n r k)).flatMap fun c =>
      (List.range (n r (k+1))).map fun d => f k c + f (k+1) d

def choices (r : List ℕ) (f : Image) (i a j : ℕ) : List V :=
  display r f i ++ (List.range (n r (j-1))).map fun c => f (j-1) c - f i a

structure Frame (w : Window) (t : ℝ) (r : List ℕ) (f : Image) : Prop where
  facts : MixedFacts r w false
  fit : Fits w t r f
  first : 2 ≤ n r 0
  second : n r 1 = 1

theorem old_n (hj : j ≤ r.length) (hi : i < j) :
    n (bump r j) i = n r i := by rw [n_bump hj,ite_eq_right hi.ne]

theorem last_n (hj : j ≤ r.length) : n r j < n (bump r j) j := by
  rw [n_bump hj,ite_eq_left rfl]
  omega

theorem last_lt (hj : j ≤ r.length) : j < (bump r j).length := by
  rw [length_bump]
  split <;> omega

theorem nonzero (h : 0 < det x y) : x ≠ 0 ∧ y ≠ 0 ∧ x+y ≠ 0 ∧ y-x ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    simp [det] at h
  · rintro rfl
    simp [det] at h
  · intro e
    rw [eq_neg_of_add_eq_zero_right e,det_neg_right,det_self,neg_zero] at h
    exact lt_irrefl _ h
  intro e
  rw [sub_eq_zero.mp e,det_self] at h
  exact lt_irrefl _ h

theorem different_dirs (h : det (x+z) (y+z) ≠ 0)
    (hu : u ≠ 0) (hv : v' ≠ 0)
    (hx : det (x+z) u = 0) (hy : det (y+z) v' = 0) : det u v' ≠ 0 := by
  intro e
  have h' : det (x+z) v' = 0 := det_line_zero hu (by rw [det_swap,hx,neg_zero]) e
  exact h (det_line_zero hv (by rw [det_swap,h',neg_zero]) (by rw [det_swap,hy,neg_zero]))

theorem difference (h : det (x+z) (y+z) = 0) : det (x+z) (y-x) = 0 := by
  rw [show y-x=y+z-(x+z) by abel,det_sub_right,h,det_self,sub_zero]

theorem Frame.option (F : Frame w t r f) (hj : j ≤ r.length)
    (H : MixedFacts (bump r j) w false)
    (hi : i+1 < j) (ha : a < n r i) :
    ∃ p ∈ choices r f i a j, ∃ v, p.At t v ∧ v ≠ 0 ∧ det (w i a + w j (n r j)) v = 0 := by
  have ha' := ha.trans_eq (old_n hj (by omega : i < j)).symm
  obtain ⟨k,hik,hkj,h⟩ := H.sums i a j (n r j) (by omega) (last_lt hj) ha' (last_n hj)
  have mid {l : ℕ} (hl : i ≤ l) (hl' : l+1 < r.length) :
      l ∈ List.range' i (r.length-1-i) :=
    List.mem_range'.mpr ⟨l-i,by omega,by simp;omega⟩
  rcases h with ⟨hk,he⟩|⟨c,d,hc,hd,ht,he⟩
  · have hm := F.facts.pos k (by omega)
    have hn : w k 0 ≠ 0 := by
      intro e
      have hh := F.facts.height k 0 (by omega) (by omega) hm
      rw [e,Complex.zero_im] at hh
      exact lt_irrefl _ hh
    refine ⟨_,List.mem_append_left _ ?_,_,F.fit k (by omega) 0 hm,hn,he⟩
    apply List.mem_flatMap.mpr
    refine ⟨k-1,mid (by omega) (by omega),?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact List.mem_cons_self
  rw [old_n hj hkj] at hc
  by_cases hu : d < n r (k+1)
  · have hk := nz (by omega : 0 < n r (k+1))
    have ho := F.facts.order k c (k+1) d (by omega) hk hc hu
    refine ⟨_,List.mem_append_left _ ?_,_,
        (F.fit k (by omega) c hc).add (F.fit (k+1) hk d hu),(nonzero ho).2.2.1,he⟩
    exact List.mem_flatMap.mpr ⟨_,mid hik hk,List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hc,List.mem_map.mpr
        ⟨_,List.mem_range.mpr hu,rfl⟩⟩)⟩
  rw [n_bump hj] at hd
  have hh : k+1 = j := by split at hd <;> omega
  have hh' : d = n r j := by rw [hh] at hu; omega
  rw [hh,hh'] at he
  have ho := F.facts.order i a k c (by omega) (by omega) ha hc
  refine ⟨_,List.mem_append_right _ ?_,_,(F.fit k (by omega) c hc).sub (F.fit i (by omega) a ha),
    (nonzero ho).2.2.2,difference he⟩
  rw [show j-1=k by omega]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr hc,rfl⟩

end Mixed

end Cert

end Directions.Critical
