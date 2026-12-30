/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ResidueDirections

/-!
# Projection without losing the vertical direction

The same finite set of direction labels can be used for every tilted chart.
The labels need only refine the equivalence relation of parallelism.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope

open LocalHasse
variable {F ι δ : Type*} [Field F] {S T : Finset ι} {x y z : ι → F} {d : ι → ι → δ}
  {V : Gauge F} {D : Finset δ} {n k L : ℕ}

def area (x y : ι → F) (i j a b : ι) : F :=
  (x i-x j)*(y a-y b) - (y i-y j)*(x a-x b)

/-- The last field is only needed on nontrivial edges, but also holds
when the difference of either pair vanishes. -/
structure Drawing (S : Finset ι) (x y : ι → F) (d : ι → ι → δ) : Prop where
  distinct : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → i = j
  triple : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ S, i ≠ j → i ≠ a → j ≠ a → area x y i j i a ≠ 0
  same : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ S, ∀ b ∈ S, d i j = d a b → area x y i j a b = 0
  symm : ∀ i j, d i j = d j i

def code (u v : F) : Option F := if u = 0 then none else some (v/u)

def direction (x y : ι → F) (i j : ι) := code (x i-x j) (y i-y j)

theorem code_parallel {u v w t : F} (h : code u v = code w t) : u*t - v*w = 0 := by
  by_cases a : u = 0
  · by_cases b : w = 0
    · simp [a,b]
    · simp [code,a,b] at h
  by_cases b : w = 0
  · simp [code,a,b] at h
  have ht : v/u = t/w := by simpa [code,a,b] using h
  rw [sub_eq_zero,mul_comm]
  exact ((div_eq_div_iff a b).mp ht).symm

theorem coordinates
    (hi : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → i = j)
    (hg : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ S, i ≠ j → i ≠ a → j ≠ a → area x y i j i a ≠ 0) :
    Drawing S x y (direction x y) := by
  refine ⟨hi,hg,fun _ _ _ _ _ _ _ _ he => code_parallel he,?_⟩
  intro i j
  rw [direction,direction,←neg_sub (x i),←neg_sub (y i)]
  simp only [code,neg_eq_zero,neg_div_neg_eq]

theorem Drawing.mono (h : Drawing S x y d) (ht : T ⊆ S) : Drawing T x y d :=
  ⟨fun i hi j hj => h.distinct i (ht hi) j (ht hj),
   fun i hi j hj a ha => h.triple i (ht hi) j (ht hj) a (ht ha),
   fun i hi j hj a ha b hb => h.same i (ht hi) j (ht hj) a (ht ha) b (ht hb), h.symm⟩

theorem Drawing.swap (h : Drawing S x y d) : Drawing S y x d := by
  have eq (i j a b : ι) : area y x i j a b = -area x y i j a b := by unfold area; ring
  refine ⟨fun i hi j hj hy hx => h.distinct i hi j hj hx hy,?_,?_,h.symm⟩
  · intro i hi j hj a ha h₁ h₂ h₃
    rw [eq]
    exact neg_ne_zero.mpr (h.triple i hi j hj a ha h₁ h₂ h₃)
  · intro i hi j hj a ha b hb he
    rw [eq,h.same i hi j hj a ha b hb he,neg_zero]

def tilt (x y : ι → F) (t : F) (i : ι) : F := x i + t * y i

theorem Drawing.tilted (h : Drawing S x y d) (t : F) : Drawing S (tilt x y t) y d := by
  have eq (i j a b : ι) : area (tilt x y t) y i j a b = area x y i j a b := by
    unfold area tilt
    ring
  refine ⟨?_,?_,?_,h.symm⟩
  · intro i hi j hj hx hy
    apply h.distinct i hi j hj _ hy
    simpa [tilt,hy] using hx
  · intro i hi j hj a ha h₁ h₂ h₃
    rw [eq]
    exact h.triple i hi j hj a ha h₁ h₂ h₃
  · intro i hi j hj a ha b hb he
    rw [eq]
    exact h.same i hi j hj a ha b hb he

theorem Drawing.regular (h : Drawing S x y d) (hx : Set.InjOn x ↑S) : Regular S x y := by
  refine ⟨hx,?_⟩
  intro i hi j hj a ha he
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hai,ha⟩ := mem_erase.mp ha
  by_contra hja
  apply h.triple i hi j hj a ha hji.symm hai.symm hja
  have ht := (div_eq_div_iff (sub_ne_zero.mpr (hx.ne hi hj hji.symm))
    (sub_ne_zero.mpr (hx.ne hi ha hai.symm))).mp he
  rw [area,sub_eq_zero,mul_comm]
  exact ht.symm

def LabelCover (S : Finset ι) (d : ι → ι → δ) (z : ι → F) (D : Finset δ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, z i ≠ z j → d i j ∈ D

theorem Drawing.decode (h : Drawing S x y d) (hx : Set.InjOn x ↑S) :
    ∃ g : δ → F, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → slope x y i j = g (d i j) := by
  have hv (u : δ) : ∃ t : F, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i j = u → slope x y i j = t := by
    by_cases hp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ d a b = u
    · obtain ⟨a,ha,b,hb,hab,rfl⟩ := hp
      refine ⟨slope x y a b,?_⟩
      intro i hi j hj hij he
      apply (div_eq_div_iff (sub_ne_zero.mpr (hx.ne hi hj hij))
        (sub_ne_zero.mpr (hx.ne ha hb hab))).mpr
      have ho := sub_eq_zero.mp (h.same _ hi _ hj _ ha _ hb he)
      exact ho.symm.trans (mul_comm ..)
    exact ⟨0,fun i hi j hj hij he => False.elim (hp ⟨i,hi,j,hj,hij,he⟩)⟩
  choose g hg using hv
  exact ⟨g,fun i hi j hj hij => hg _ i hi j hj hij rfl⟩

theorem Drawing.convert (h : Drawing S x y d) (hx : Set.InjOn x ↑S) (hc : LabelCover S d z D) :
    ∃ E : Finset F, E.card ≤ D.card ∧ Covers S x y z E := by
  obtain ⟨g,hg⟩ := h.decode hx
  refine ⟨D.image g,card_image_le,?_⟩
  intro i hi j hj he
  exact mem_image.mpr ⟨d i j,hc i hi j hj he,(hg _ hi _ hj (ne_of_apply_ne z he)).symm⟩

theorem Drawing.separating [CharZero F] (h : Drawing S x y d)
    (hp : ∃ u : F, u ≠ 0 ∧ V.ge 1 u) :
    ∃ t : F, V.ge 1 t ∧ Set.InjOn (tilt x y t) ↑S := by
  obtain ⟨u,hu,hv⟩ := hp
  have hin : Function.Injective (fun j : ℕ => u * (j : F)) :=
    fun _ _ he => Nat.cast_injective (mul_left_cancel₀ hu he)
  let f : ι × ι → F := fun p => (x p.2-x p.1) / (y p.1-y p.2)
  obtain ⟨t,⟨r,rfl⟩,ht⟩ := (Set.infinite_range_of_injective hin).exists_notMem_finset
    ((S ×ˢ S).image f)
  refine ⟨_,V.ge_mul hv (V.ge_natCast r),?_⟩
  intro i hi j hj he
  unfold tilt at he
  by_cases hy : y i = y j
  · exact h.distinct _ hi _ hj (by simpa [hy] using he) hy
  apply False.elim
  apply ht
  refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
  change (x j-x i) / (y i-y j) = _
  rw [div_eq_iff (sub_ne_zero.mpr hy)]
  linear_combination -he

/-- A projection may need a small perturbation. It leaves all residues unchanged. -/
theorem Drawing.chart [CharZero F] (h : Drawing S x y d)
    (hp : ∃ u : F, u ≠ 0 ∧ V.ge 1 u) (hy : ∀ i ∈ S, V.ge 0 (y i))
    (hr : Residues V S x z) (hc : LabelCover S d z D) :
    ∃ (x' : ι → F) (E : Finset F), Regular S x' y ∧ Residues V S x' z ∧
      E.card ≤ D.card ∧ Covers S x' y z E := by
  obtain ⟨t,ht,hx⟩ := h.separating hp
  obtain ⟨E,he,hE⟩ := (h.tilted t).convert hx hc
  refine ⟨_,E,(h.tilted t).regular hx,⟨?_,hr.separate⟩,he,hE⟩
  intro i hi
  rw [tilt,add_sub_right_comm]
  exact V.ge_add (hr.close _ hi) (V.ge_mul ht (hy i hi))

theorem Drawing.two [CharZero F] (h : Drawing S x y d)
    (hp : ∃ u : F, u ≠ 0 ∧ V.ge 1 u) (hy : ∀ i ∈ S, V.ge 0 (y i))
    (hr : Residues V S x z) (hc : LabelCover S d z D)
    (hb : LocalBound V n k L) (hn : S.card ≤ n) (hm : (S.image z).card = 2) :
    S.card ≤ D.card + (k + 2 * L) := by
  obtain ⟨x',E,hg,hz,he,hE⟩ := h.chart hp hy hr hc
  exact (cross_two hb hn hg hE hz hm).trans (Nat.add_le_add_right he _)

theorem Drawing.uniform [CharZero F] (h : Drawing S x y d)
    (hp : ∃ u : F, u ≠ 0 ∧ V.ge 1 u) (hy : ∀ i ∈ S, V.ge 0 (y i))
    (hr : Residues V S x z) (hc : LabelCover S d z D)
    (hb : LocalBound V n k L) (hn : S.card ≤ n) (hm : 1 < (S.image z).card) :
    (S.card - D.card) * (S.card + k - D.card) ≤ S.card * (k + L) := by
  obtain ⟨x',E,hg,hz,he,hE⟩ := h.chart hp hy hr hc
  exact (Nat.mul_le_mul (Nat.sub_le_sub_left he _) (Nat.sub_le_sub_left he _)).trans
    (cross_uniform hb hn hg hE hz hm)

end Directions.MarkedSlope
