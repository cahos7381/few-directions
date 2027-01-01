/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedTable

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

variable {w : Window} {f : Image} {t : ℝ} {r : List ℕ} {i j a b : ℕ}
  {v : V} {z : ℂ}

def signX (p : V) := p.x * p.d

theorem xPos (h : v.At t z) (he : 0 < z.re) : (signX v).Pos t := by
  obtain ⟨d,hd,hn,hx,_⟩ := h
  refine ⟨_,hx.mul hd,?_⟩
  rw [show d*z.re*d=d^2*z.re by ring]
  exact mul_pos (sq_pos_of_ne_zero hn) he

def available (r : List ℕ) (f : Image) (i j b : ℕ) : List V :=
  (List.range' i (j-i)).flatMap fun k =>
    (if i < k then [f k 0] else []) ++
    (List.range (n r k)).flatMap fun c =>
      (List.range (if k+1=j then b+1 else n r (k+1))).map fun d => f k c + f (k+1) d

theorem available_complete (H : MixedFacts r w false) (h : Fits w t r f)
    (hj : j < r.length) (hx : MixedHit r w i j b z) :
    ∃ u ∈ available r f i j b, ∃ y, u.At t y ∧ det z y = 0 := by
  obtain ⟨k,hi,hk,hx⟩ := hx
  have hk' : k ∈ List.range' i (j-i) := List.mem_range'.mpr ⟨k-i,by omega,by simp;omega⟩
  rcases hx with ⟨hg,he⟩|⟨c,d,hc,hd,hb,he⟩
  · refine ⟨_,?_,_,h k (by omega) 0 (H.pos _ (by omega)),he⟩
    exact List.mem_flatMap.mpr ⟨_,hk',List.mem_append_left _
      (by rw [ite_eq_left hg];exact List.mem_singleton_self _)⟩
  refine ⟨_,?_,_,(h k (by omega) c hc).add (h (k+1) (by omega) d hd),he⟩
  have h' : d < (if k+1=j then b+1 else n r (k+1)) := by split <;> grind
  exact List.mem_flatMap.mpr ⟨_,hk',List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr hc,List.mem_map.mpr ⟨_,List.mem_range.mpr h',rfl⟩⟩)⟩

def before (r : List ℕ) (f : Image) (j b : ℕ) :=
  (List.range (j-1)).flatMap fun i =>
    (List.range (n r i)).map fun a =>
      (available r f i j b).map fun u => V.cross (f i a + f j b) u

def diagonal (r : List ℕ) (f : Image) (j b : ℕ) :=
  if b = 0 then [] else
  (List.range (n r (j-1)-1)).map fun a =>
    [V.cross (f (j-1) (a+1) + f j b) (f (j-1) a + f j (b-1))]

def rows (r : List ℕ) (f : Image) :=
  (List.range' 2 (r.length-2)).flatMap fun j =>
    (List.range (n r j)).flatMap fun b =>
      before r f j b ++ diagonal r f j b

theorem before_hits (H : MixedFacts r w false) (h : Fits w t r f)
    (hj : j < r.length) (hb : b < n r j) (L : List Poly) (hL : L ∈ before r f j b) :
    ∃ u ∈ L, u.At t 0 := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hL
  have hi' := List.mem_range.mp hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have ha' := List.mem_range.mp ha
  have hx := H.sums i a j b (by omega) hj ha' hb
  obtain ⟨u,hu,_,hu',he⟩ := available_complete H h hj hx
  exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,((h i (by omega) a ha').add (h j hj b hb)).detEq hu' he⟩

theorem diagonal_hits (H : MixedFacts r w false) (h : Fits w t r f)
    (hj0 : 2 ≤ j) (hj : j < r.length) (hb : b < n r j)
    (L : List Poly) (hL : L ∈ diagonal r f j b) : ∃ u ∈ L, u.At t 0 := by
  unfold diagonal at hL
  split at hL
  · simp at hL
  next hn =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hL
    have ha' := List.mem_range.mp ha
    have he := H.diagonal (j-1) a (b-1) (by omega) (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)];omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j),Nat.sub_add_cancel (by omega : 1 ≤ b)] at he
    exact ⟨_,List.mem_singleton_self _,
      ((h (j-1) (by omega) (a+1) (by omega)).add (h j hj b hb)).detEq
        ((h (j-1) (by omega) a (by omega)).add (h j hj (b-1) (by omega))) he⟩

def positive (r : List ℕ) (f : Image) : List Poly :=
  (List.range (n r 0-1)).map (fun a => signX (f 0 (a+1)-f 0 a)) ++
  (List.range' 2 (r.length-2)).flatMap fun j =>
    (List.range (n r j)).flatMap fun b =>
      [(f j b).signY, if b=0 then V.signCross (f (j-1) 0) (f j b)
        else (f j b-f j (b-1)).signY]

def problem (r : List ℕ) (f : Image) : Problem :=
  ⟨positive r f,[Poly.X-1,Poly.X-2],rows r f⟩

theorem holds (H : MixedFacts r w false) (h : Fits w t r f) (hn1 : t ≠ 1) (hn2 : t ≠ 2) :
    (problem r f).Holds t := by
  have ht := H.two
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hi' := List.mem_range.mp hi
      apply xPos ((h 0 (by omega) (i+1) (by omega)).sub (h 0 (by omega) i (by omega)))
      rw [Complex.sub_re]
      exact sub_pos.mpr (H.radii i (i+1) (by omega) (by omega))
    obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp he
    have hl := List.mem_range'.mp hj
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hj'
    have hb := List.mem_range.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb'
    rcases hb' with rfl|rfl
    · exact (h j (by omega) b hb).yPos (H.height _ _ (by omega) (by omega) hb)
    split
    · exact (h _ (by omega) _ (H.pos _ (by omega))).detPos (h j (by omega) b hb)
        (H.order _ _ _ _ (by omega) (by omega) (H.pos _ (by omega)) hb)
    apply ((h j (by omega) b hb).sub (h j (by omega) (b-1) (by omega))).yPos
    rw [Complex.sub_im]
    exact sub_pos.mpr (H.radial _ _ _ (by omega) (by omega) (by omega) hb)
  · intro a ha
    change a ∈ [Poly.X-1,Poly.X-2] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨_,(Poly.atX t).sub (Poly.at1 t),sub_ne_zero.mpr hn1⟩
    have ha := Poly.atInt t 2
    rw [Int.cast_ofNat] at ha
    exact ⟨_,(Poly.atX t).sub ha,sub_ne_zero.mpr hn2⟩
  intro L hL
  obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hL
  have hl := List.mem_range'.mp hj
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hj'
  have hb := List.mem_range.mp hb
  rcases List.mem_append.mp hb' with he|he
  · exact before_hits H h (by omega) hb L he
  exact diagonal_hits H h (by omega) (by omega) hb L he

end Mixed

end Cert

end Directions.Critical
