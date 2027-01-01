/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertVector
public import Critical31.Singleton.SingleWindow

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Single

open IndexedSpokes

def fixed (f : ℕ → V) (i m : ℕ) : List V :=
  (List.range' (i+1) (m-(i+1))).flatMap fun k => [f (k-1) + f k, f k]

def sums (f : ℕ → V) (i m : ℕ) := fixed f i m ++ [f (m-1) + f m]
def lines (f : ℕ → V) (i m : ℕ) := fixed f i m ++ [f (m-1) - f i]
def lead (f : ℕ → V) (m : ℕ) (aa : Bool) :=
  if aa then [f (m-1)] else lines f (m-2) m

def targets (f : ℕ → V) (m : ℕ) (aa : Bool) : List V :=
  ((List.range 3).filter (fun j => j != m-2)).flatMap fun j =>
    (lead f m aa).flatMap fun u =>
      (lines f j m).map fun v => V.intersect (f (m-2)) (f j) u v

def Fits (w : ℕ → ℂ) (t : ℝ) (f : ℕ → V) (m : ℕ) :=
  ∀ i, i < m → (f i).At t (w i)

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ} {f : ℕ → V} {i m n : ℕ}
  {x : ℂ} {aa : Bool}

theorem fixed_complete (h : Fits w t f m) (hx : x ∈ fixedLabels w i m) :
    ∃ a ∈ fixed f i m, a.At t x := by
  obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp hx
  have hm := List.mem_range'.mp hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact ⟨_,List.mem_flatMap.mpr ⟨k,hk,by exact List.mem_cons_self⟩,
      (h (k-1) (by omega)).add (h k (by omega))⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨k,hk,by simp⟩,h k (by omega)⟩

theorem sums_complete (h : Fits w t f n) (hm : m < n) (hx : x ∈ sumLabels w i m) :
    ∃ a ∈ sums f i m, a.At t x := by
  rcases List.mem_append.mp hx with h1|h1
  · obtain ⟨a,ha,he⟩ := fixed_complete (fun i hi => h i (hi.trans hm)) h1
    exact ⟨a,List.mem_append_left _ ha,he⟩
  obtain rfl := List.mem_singleton.mp h1
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),
    (h (m-1) (by omega)).add (h _ hm)⟩

theorem lines_complete (h : Fits w t f m) (hi : i < m) (hx : x ∈ linesTo w i m) :
    ∃ a ∈ lines f i m, a.At t x := by
  rcases List.mem_append.mp hx with h1|h1
  · obtain ⟨a,ha,he⟩ := fixed_complete h h1
    exact ⟨a,List.mem_append_left _ ha,he⟩
  obtain rfl := List.mem_singleton.mp h1
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),
    (h (m-1) (by omega)).sub (h _ hi)⟩

theorem lead_complete (h : Fits w t f m) (hm : 4 ≤ m) (hx : x ∈ leadLines w m aa) :
    ∃ a ∈ lead f m aa, a.At t x := by
  cases aa
  · exact lines_complete h (i:=m-2) (by omega) hx
  obtain rfl := List.mem_singleton.mp (show x ∈ [w (m-1)] from hx)
  exact ⟨_,List.mem_singleton_self _,h _ (by omega)⟩

theorem targets_complete (H : C.SingleWindow l w) (h : Fits w t f m)
    (hl : 4 ≤ m) (hm : m < 9) (ha : aa = true → C.AllA)
    (hn : turn (w 0) (w 1) (w 2) ≠ 0) :
    ∃ a ∈ targets f m aa, a.At t (w m) := by
  obtain ⟨j,hj,hj',u,hu,v,hv,hd,he⟩ := H.extend m aa hl hm ha hn
  obtain ⟨r,hr,hr'⟩ := lead_complete h hl hu
  obtain ⟨s,hs,hs'⟩ := lines_complete h (show j < m by omega) hv
  rw [he]
  refine ⟨_,?_,(h (m-2) (by omega)).intersect (h j (by omega)) hr' hs' hd⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,
      bne_iff_ne.mpr hj'⟩,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩

end Single

end Cert

end Directions.Critical
