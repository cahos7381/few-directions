/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexMagnitudes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Singleton gaps and the five possible labels across three consecutive gaps. -/

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ} {a b c d u v x y r t : ℝ} {w : ℂ}

theorem gap_single (i : ℤ) (ha : C.d i = 1) (hb : C.d (i+1) = 1)
    (hw : code w ∈ C.D) (hl : 0 < det (C.p i) w) (hu : 0 < det w (C.p (i+1))) :
    ∃ r : ℝ, 0 < r ∧ w = r • (C.p i + C.p (i+1)) := by
  obtain ⟨a,ha',b,hb',r,hr,he⟩ := C.gap i w hw hl hu
  rw [C.A_of_d_eq_one ha,mem_singleton] at ha'
  rw [C.A_of_d_eq_one hb,mem_singleton] at hb'
  rw [ha',hb',one_smul,one_smul] at he
  exact ⟨r,hr,he⟩

theorem gap_single_det (i : ℤ) (ha : C.d i = 1) (hb : C.d (i+1) = 1)
    (hw : code w ∈ C.D) (hl : 0 < det (C.p i) w) (hu : 0 < det w (C.p (i+1))) :
    det w (C.p i + C.p (i+1)) = 0 := by
  obtain ⟨r,_,he⟩ := C.gap_single i ha hb hw hl hu
  rw [he,det_smul_left,det_self,mul_zero]

theorem five_labels (i : ℤ) (ha : C.d i = 1) (hb : C.d (i+1) = 1)
    (hc : C.d (i+2) = 1) (hd : C.d (i+3) = 1)
    (hw : code w ∈ C.D) (hl : 0 < det (C.p i) w) (hu : 0 < det w (C.p (i+3))) :
    det w (C.p i + C.p (i+1)) = 0 ∨
    det w (C.p (i+1)) = 0 ∨
    det w (C.p (i+1) + C.p (i+2)) = 0 ∨
    det w (C.p (i+2)) = 0 ∨
    det w (C.p (i+2) + C.p (i+3)) = 0 := by
  rcases lt_trichotomy 0 (det w (C.p (i+1))) with ht|ht|ht
  · exact Or.inl (C.gap_single_det i ha hb hw hl ht)
  · exact Or.inr (Or.inl ht.symm)
  refine Or.inr (Or.inr ?_)
  rcases lt_trichotomy 0 (det w (C.p (i+2))) with hs|hs|hs
  · left
    rw [show i+2=i+1+1 by omega] at hs hc ⊢
    exact C.gap_single_det (i+1) hb hc hw (by rw [det_swap];linarith) hs
  · exact Or.inr (Or.inl hs.symm)
  right
  right
  rw [show i+3=i+2+1 by omega] at hu hd ⊢
  exact C.gap_single_det (i+2) hc hd hw (by rw [det_swap];linarith) hu

theorem sum_three_dir (hs : 4 ≤ C.s) (i : ℤ) :
    code (C.p i + C.p (i+3)) ∈ C.D := by
  have hh := (C.oddDir i (i+3) (by omega) (by omega) (by rw [Int.odd_iff];omega)
    _ (C.one _) _ (C.one _)).1
  simpa only [one_smul] using hh

theorem sum_three_labels (hs : 4 ≤ C.s) (i : ℤ)
    (ha : C.d i = 1) (hb : C.d (i+1) = 1) (hc : C.d (i+2) = 1) (hd : C.d (i+3) = 1) :
    let w := C.p i + C.p (i+3)
    det w (C.p i + C.p (i+1)) = 0 ∨
    det w (C.p (i+1)) = 0 ∨
    det w (C.p (i+1) + C.p (i+2)) = 0 ∨
    det w (C.p (i+2)) = 0 ∨
    det w (C.p (i+2) + C.p (i+3)) = 0 := by
  have hp := C.order i (i+3) (by omega) (by omega)
  apply C.five_labels i ha hb hc hd (C.sum_three_dir hs i)
  · rwa [det_add_right,det_self,zero_add]
  rwa [det_add_left,det_self,add_zero]

def Five (u v c d : ℝ) :=
  (u+1)*c = v*(d+1) ∨ c=v ∨ c+d=u+v ∨ d=u ∨ u*(c+1)=d*(v+1)

theorem four_vector {X Y Z W : ℂ} (hp : 0 < det Y Z) (ho : 0 < det X W)
    (hx : X = u • Y - v • Z) (hw : W = c • Z - d • Y)
    (he : det (X+W) (X+Y) = 0 ∨ det (X+W) Y = 0 ∨ det (X+W) (Y+Z) = 0 ∨
      det (X+W) Z = 0 ∨ det (X+W) (Z+W) = 0) : v*d < u*c ∧ Five u v c d := by
  have h₁ : det X Y = v * det Y Z := by
    rw [hx,det_sub_left,det_smul_left,det_smul_left,det_self,det_swap Y Z]
    ring
  have h₂ : det X Z = u * det Y Z := by
    rw [hx,det_sub_left,det_smul_left,det_smul_left,det_self]
    ring
  have h₃ : det W Y = -c * det Y Z := by
    rw [hw,det_sub_left,det_smul_left,det_smul_left,det_self,det_swap Y Z]
    ring
  have h₄ : det W Z = -d * det Y Z := by
    rw [hw,det_sub_left,det_smul_left,det_smul_left,det_self]
    ring
  have h₅ : det X W = (u*c-v*d) * det Y Z := by
    rw [hw,det_sub_right,det_smul_right,det_smul_right,h₁,h₂]
    ring
  have h₆ := det_swap X W
  rw [h₅] at ho
  refine ⟨sub_pos.mp (pos_of_mul_pos_left ho hp.le),?_⟩
  simp only [det_add_left,det_add_right,det_self,h₆,h₁,h₂,h₃,h₄,h₅] at he
  rcases he with he|he|he|he|he
  · exact Or.inl (mul_right_cancel₀ hp.ne' (by linarith only [he]))
  · exact Or.inr (Or.inl (mul_right_cancel₀ hp.ne' (by linarith only [he])))
  · exact Or.inr (Or.inr (Or.inl (mul_right_cancel₀ hp.ne' (by linarith only [he]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mul_right_cancel₀ hp.ne' (by linarith only [he])))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (mul_right_cancel₀ hp.ne' (by linarith only [he])))))

theorem four_criterion (hs : 4 ≤ C.s) (i : ℤ)
    (ha : C.d i = 1) (hb : C.d (i+1) = 1) (hc : C.d (i+2) = 1) (hd : C.d (i+3) = 1)
    (hx : C.p i = u • C.p (i+1) - v • C.p (i+2))
    (hw : C.p (i+3) = c • C.p (i+2) - d • C.p (i+1)) :
    v*d < u*c ∧ Five u v c d :=
  four_vector (C.order _ _ (by omega) (by omega)) (C.order _ _ (by omega) (by omega))
    hx hw (C.sum_three_labels hs i ha hb hc hd)

end IndexedSpokes

end Directions.Critical
