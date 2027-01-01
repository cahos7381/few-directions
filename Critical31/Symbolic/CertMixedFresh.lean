/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedOptions

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

open IndexedSpokes

def three (r : List ℕ) (f : Image) (j : ℕ) :=
  let x := f (j-2) 0
  let y := f (j-1) (n r (j-1)-1)
  [x+y,y,y-x]

def freshPoints (r : List ℕ) (f : Image) (j : ℕ) : List V :=
  [0,1].flatMap fun b =>
    (three r f j).flatMap fun u =>
      (choices r f 0 b j).map fun v =>
        V.intersect (f (j-2) 0) (f 0 b) u v

def origin : V := ⟨0,0,1⟩
def morePoints (r : List ℕ) (f : Image) (j : ℕ) : List V :=
  (choices r f (j-2) 0 j).map fun v => V.intersect origin (f (j-2) 0) (f j 0) v

variable {w : Window} {f : Image} {t : ℝ} {r : List ℕ} {i j a b : ℕ}
  {x y z : ℂ}

theorem atOrigin (t : ℝ) : origin.At t 0 := by
  refine ⟨1,Poly.at1 _,one_ne_zero,?_,?_⟩
  · rw [Complex.zero_re,mul_zero]
    exact Poly.at0 t
  rw [Complex.zero_im,mul_zero]
  exact Poly.at0 t

theorem Frame.three (F : Frame w t r f) (hj : j = r.length)
    (H : MixedFacts (bump r j) w false) :
    ∃ u ∈ Mixed.three r f j, ∃ y, u.At t y ∧ y ≠ 0 ∧ det (w (j-2) 0 + w j (n r j)) y = 0 := by
  have hh := F.facts.two
  have hs := last_lt hj.le
  have hu : 0 < n r (j-2) := F.facts.pos _ (by omega)
  have hv : 0 < n r (j-1) := F.facts.pos _ (by omega)
  have h' : n r (j-1)-1 < n r (j-1) := by omega
  have hx := F.fit (j-2) (by omega) _ hu
  have hy := F.fit (j-1) (by omega) _ h'
  have ho := nonzero (F.facts.order (j-2) 0 (j-1) _ (by omega) (by omega) hu h')
  have he := H.three (j-2) (by omega)
  dsimp only at he
  rw [show j-2+1=j-1 by omega,show j-2+2=j by omega,old_n hj.le (by omega : j-1 < j)] at he
  rw [outside hj.ge]
  rcases he with he|he|he
  · exact ⟨_,List.mem_cons_self,_,hx.add hy,ho.2.2.1,he⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,_,hy,ho.2.1,he⟩
  exact ⟨_,by simp [Mixed.three],_,hy.sub hx,ho.2.2.2,difference he⟩

theorem Frame.separate (F : Frame w t r f) {z : ℂ} (hz : 0 < z.im) :
    det (w 0 0+z) (w 0 1+z) ≠ 0 := by
  have h := F.first
  have hr := F.facts.radii 0 1 (by decide) (by omega)
  rw [det,Complex.add_re,Complex.add_re,Complex.add_im,Complex.add_im,
    F.facts.horizontal 0 (by omega),F.facts.horizontal 1 (by omega)]
  intro he
  have hh : 0 < ((w 0 1).re-(w 0 0).re)*z.im := mul_pos (sub_pos.mpr hr) hz
  exact hh.ne' (by linear_combination -he)

theorem Frame.pick (F : Frame w t r f) {x z : ℂ} (hz : 0 < z.im) (hx : x+z ≠ 0) :
    ∃ b ∈ ([0,1] : List ℕ), det (x+z) (w 0 b + z) ≠ 0 := by
  by_cases h : det (x+z) (w 0 0+z) = 0
  · exact ⟨1,by simp,fun he => F.separate hz (det_line_zero hx h he)⟩
  exact ⟨0,by simp,h⟩

theorem Frame.fresh (F : Frame w t r f) (hj : j = r.length)
    (H : MixedFacts (bump r j) w false) :
    ∃ u ∈ freshPoints r f j, u.At t (w j (n r j)) := by
  have hs := F.facts.two
  have hh := last_lt hj.le
  have hh' := last_n hj.le
  have hy := H.height j _ (by omega) hh hh'
  have hi := F.facts.pos (j-2) (by omega)
  have hne := (nonzero (H.order (j-2) 0 j _ (by omega) hh
    (hi.trans_eq (old_n hj.le (by omega : j-2 < j)).symm) hh')).2.2.1
  obtain ⟨b,hb,hb'⟩ := F.pick hy hne
  have hl : b < n r 0 := by
    have h := F.first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  obtain ⟨u,hu,x,hx,hx',he⟩ := F.three hj H
  obtain ⟨v,hv,y,hy',hy'',he'⟩ := F.option hj.le H (by omega : 0+1 < j) hl
  have hg := different_dirs hb' hx' hy'' he he'
  have h := (F.fit (j-2) (by omega) 0 hi).intersect (F.fit 0 (by omega) b hl) hx hy' hg
  rw [← line_intersection he he' hg] at h
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hb,List.mem_flatMap.mpr ⟨_,hu,
    List.mem_map.mpr ⟨_,hv,rfl⟩⟩⟩,h⟩

theorem Frame.more (F : Frame w t r f) (hj : j+1 = r.length) (hl : 2 ≤ j)
    (H : MixedFacts (bump r j) w false) :
    ∃ u ∈ morePoints r f j, u.At t (w j (n r j)) := by
  have hm : j < r.length := by omega
  have h := F.facts.pos j hm
  have hh := last_lt hm.le
  have hh' := last_n hm.le
  have hi := F.facts.pos (j-2) (by omega)
  have ho := H.order (j-2) 0 j 0 (by omega) hh
    (hi.trans_eq (old_n hm.le (by omega : j-2 < j)).symm) (h.trans hh')
  have he : det (0+w j (n r j)) (w j 0) = 0 := by
    rw [zero_add]; exact H.along _ _ _ hh hh' (h.trans hh')
  obtain ⟨v,hv,y,hy,hy',he'⟩ := F.option hm.le H (by omega : j-2+1 < j) hi
  have hg : det (w j 0) y ≠ 0 := by
    intro h0
    have h1 := det_line_zero hy' (by rw [det_swap,h0,neg_zero]) (by rw [det_swap,he',neg_zero])
    rw [det_add_right,det_swap (w (j-2) 0),det_swap (w j (n r j)),
      H.along _ _ _ hh hh' (h.trans hh')] at h1
    linarith only [ho,h1]
  have hu := (atOrigin t).intersect (F.fit (j-2) (by omega) 0 hi) (F.fit j hm 0 h) hy hg
  rw [← line_intersection he he' hg] at hu
  exact ⟨_,List.mem_map.mpr ⟨_,hv,rfl⟩,hu⟩

end Mixed

end Cert

end Directions.Critical
