module

public import Lift30.Flows.Gauge

/-! # Quantitative propagation of bounded tangent errors

The determinant of a pair of lines is a slope difference. A target
viewing three noncollinear anchors has at least one usable pair. -/

@[expose] public section

noncomputable section
namespace Lift30

def angleGap (g : ℝ) : ℝ := g^2/512

def lineCost (g : ℝ) : ℝ := 2 + 4/angleGap g

def targetCost (g : ℝ) : ℝ := lineCost g*(1+3*lineCost g)

theorem angleGap_pos {g : ℝ} (hg : 0 < g) : 0 < angleGap g := by
  unfold angleGap
  positivity

theorem lineCost_pos {g : ℝ} (hg : 0 < g) : 0 < lineCost g := by
  have := angleGap_pos hg
  unfold lineCost
  positivity

theorem targetCost_pos {g : ℝ} (hg : 0 < g) : 0 < targetCost g := by
  have := lineCost_pos hg
  unfold targetCost
  positivity

theorem InteriorTime.abs_le_one {g t : ℝ} (hg : 0 < g) (ht : InteriorTime g t) :
    |t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hg,ht.1,ht.2]

theorem two_lines {g X Y s t M : ℝ} (hg : 0 < g)
    (hs : |s| ≤ 1) (hgap : angleGap g ≤ |s-t|)
    (h₁ : |Y-s*X| ≤ M) (h₂ : |Y-t*X| ≤ M) :
    |X| ≤ (1+2/angleGap g)*M ∧ |Y| ≤ (1+2/angleGap g)*M := by
  have hp := angleGap_pos hg
  have hM := (abs_nonneg _).trans h₁
  have hx : |X| ≤ 2/angleGap g*M := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ |X| * |s-t| := mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
      _ = |(Y-t*X)-(Y-s*X)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |Y-t*X| + |Y-s*X| := abs_sub _ _
      _ ≤ 2*M := by linarith only [h₁,h₂]
  refine ⟨by linarith only [hx,hM],?_⟩
  have hy := abs_add_le (Y-s*X) (s*X)
  rw [sub_add_cancel,abs_mul] at hy
  linarith only [hy,hx,h₁,mul_le_of_le_one_left (abs_nonneg X) hs]

variable {I : Type*} {v y A B : I → ℝ} {i j k p q : I} {g H L : ℝ}

theorem EdgeBound.single (he : EdgeBound v y A B H p i)
    (hi : MarkBound A B L i) (hs : |secTime v y p i| ≤ 1) :
    |B p - secTime v y p i*A p| ≤ 2*H+2*L := by
  have h := abs_add_le (markEdge v y A B p i) (B i-secTime v y p i*A i)
  rw [show markEdge v y A B p i + (B i-secTime v y p i*A i) =
    B p - secTime v y p i*A p by unfold markEdge; ring] at h
  have hb := abs_sub (B i) (secTime v y p i*A i)
  rw [abs_mul] at hb
  unfold EdgeBound at he
  linarith only [h,hb,he,hi.1,hi.2,mul_le_of_le_one_left (abs_nonneg (A i)) hs]

theorem marks_two_anchors (hg : 0 < g)
    (hi : MarkBound A B L i) (hj : MarkBound A B L j)
    (hpi : EdgeBound v y A B H p i) (hpj : EdgeBound v y A B H p j)
    (hsi : |secTime v y p i| ≤ 1) (hsj : |secTime v y p j| ≤ 1)
    (hd : angleGap g ≤ |secTime v y p i-secTime v y p j|) :
    MarkBound A B (lineCost g*(H+L)) p := by
  have h := two_lines hg hsi hd (hpi.single hi hsi) (hpj.single hj hsj)
  have he : (1+2/angleGap g)*(2*H+2*L) = lineCost g*(H+L) := by unfold lineCost; ring
  rwa [he] at h

theorem triangle_transfer (hv : Function.Injective v) (y : I → ℝ) (p i j : I) :
    (secTime v y p i - secTime v y i j)*(v i-v j) =
      (secTime v y p i - secTime v y p j)*(v p-v j) := by
  linarith only [secTime_eq hv y p i,secTime_eq hv y i j,secTime_eq hv y p j]

theorem triangle_small (hv : Function.Injective v) (hg : 0 < g)
    (hij : g ≤ |v i-v j|) (hpj : |v p-v j| ≤ 2)
    (hs : |secTime v y p i-secTime v y p j| < angleGap g) :
    |secTime v y p i-secTime v y i j| < g/256 := by
  apply lt_of_mul_lt_mul_right _ hg.le
  have he := congrArg abs (triangle_transfer hv y p i j)
  rw [abs_mul,abs_mul] at he
  calc
    _ ≤ |secTime v y p i-secTime v y i j| * |v i-v j| :=
      mul_le_mul_of_nonneg_left hij (abs_nonneg _)
    _ = _ := he
    _ ≤ |secTime v y p i-secTime v y p j| * 2 :=
      mul_le_mul_of_nonneg_left hpj (abs_nonneg _)
    _ < _ := by unfold angleGap at hs; linarith only [hs]

theorem target_gap (hv : Function.Injective v) (hg : 0 < g)
    (hij : g ≤ |v i-v j|) (hik : g ≤ |v i-v k|)
    (hpj : |v p-v j| ≤ 2) (hpk : |v p-v k| ≤ 2)
    (hgap : g/128 < |secTime v y i j-secTime v y i k|) :
    angleGap g ≤ |secTime v y p i-secTime v y p j| ∨
      angleGap g ≤ |secTime v y p i-secTime v y p k| := by
  by_contra! hn
  have h₁ := triangle_small hv hg hij hpj hn.1
  have h₂ := triangle_small hv hg hik hpk hn.2
  have h₃ := abs_sub_le (secTime v y i j) (secTime v y p i) (secTime v y i k)
  rw [abs_sub_comm (secTime v y i j) (secTime v y p i)] at h₃
  linarith only [h₁,h₂,h₃,hgap]

theorem marks_three_anchors (hv : Function.Injective v) (hg : 0 < g)
    (hij : g ≤ |v i-v j|) (hik : g ≤ |v i-v k|)
    (hpj : |v p-v j| ≤ 2) (hpk : |v p-v k| ≤ 2)
    (hgap : g/128 < |secTime v y i j-secTime v y i k|)
    (hi : MarkBound A B L i) (hj : MarkBound A B L j) (hk : MarkBound A B L k)
    (hei : EdgeBound v y A B H p i) (hej : EdgeBound v y A B H p j)
    (hek : EdgeBound v y A B H p k)
    (hsi : |secTime v y p i| ≤ 1) (hsj : |secTime v y p j| ≤ 1)
    (hsk : |secTime v y p k| ≤ 1) :
    MarkBound A B (lineCost g*(H+L)) p := by
  rcases target_gap hv hg hij hik hpj hpk hgap with hd | hd
  · exact marks_two_anchors hg hi hj hei hej hsi hsj hd
  · exact marks_two_anchors hg hi hk hei hek hsi hsk hd

end Lift30
