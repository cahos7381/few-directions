/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ReducedPlane

/-!
# Obstructions from a reduction with no collinear triple

The configuration is counted over the original field. Only the distinct
occupied residue positions are required to form an arc after reduction.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope
open LocalHasse

variable {F ι δ : Type*} [Field F] {V : Gauge F} {x y : ι → F} {d : ι → ι → δ}
  {S : Finset ι} {p e n r m : ℕ} {a b : V.residue × V.residue}

theorem Integral.cluster (h : Integral V S x y) (ha : a ∈ cloud V S x y) :
    ∃ u : F × F, Cluster V x y (cell V S x y a) u ∧ V.red u.1 = a.1 ∧ V.red u.2 = a.2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  refine ⟨(x i,y i),⟨⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,h.x _ hi,h.y _ hi,?_,?_⟩,rfl,rfl⟩
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact (V.red_eq (h.x _ hj) (h.x _ hi)).mp (congrArg Prod.fst he)
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact (V.red_eq (h.y _ hj) (h.y _ hi)).mp (congrArg Prod.snd he)

theorem cells_across (d : ι → ι → δ) (hne : a ≠ b) :
    across d (cell V S x y a) (cell V S x y b) ⊆ over V S x y d (dir a b) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨hi,hj⟩ := mem_product.mp hu
  obtain ⟨hi,hea⟩ := mem_filter.mp hi
  obtain ⟨hj,heb⟩ := mem_filter.mp hj
  exact mem_image.mpr
    ⟨u,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,by rw [hea,heb]; exact ⟨hne,rfl⟩⟩,rfl⟩

variable [CharZero F]

theorem Drawing.pair_price (h : Drawing S x y d) (hp : Place V p e) (hg : Integral V S x y)
    (ha : a ∈ cloud V S x y) (hb : b ∈ cloud V S x y) (hne : a ≠ b) :
    mass V S x y a + mass V S x y b ≤ (over V S x y d (dir a b)).card + loss p e S.card := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := hg.cluster ha
  obtain ⟨v,hv,hv₁,hv₂⟩ := hg.cluster hb
  have hs : Separated V u v := by
    rw [Separated,V.unit_sub_iff hu.integralX hv.integralX,V.unit_sub_iff hu.integralY hv.integralY,
      hu₁,hv₁,hu₂,hv₂]
    by_cases he : a.1 = b.1
    · exact Or.inr fun he' => hne (Prod.ext he he')
    exact Or.inl he
  exact (h.pair hp hu hv cell_sub cell_sub hs).trans
    (Nat.add_le_add_right (card_le_card (cells_across d hne)) _)

theorem Drawing.capacity (h : Drawing S x y d) (hp : Place V p e) (hg : Integral V S x y)
    (hc : Arc (cloud V S x y)) :
    Capacity (cloud V S x y) dir (mass V S x y) (fun a b => over V S x y d (dir a b))
      (allDirs d S) (loss p e S.card) := by
  refine ⟨hc.drawing.proper,fun _ _ _ _ _ => over_sub,?_,?_⟩
  · exact fun _ ha _ hb hne => h.pair_price hp hg ha hb hne
  exact fun _ _ _ _ _ _ _ _ _ _ hne => h.over_disjoint hg hne

theorem Drawing.cap_double (h : Drawing S x y d) (hp : Place V p e) (hg : Integral V S x y)
    (hc : Arc (cloud V S x y)) (hr : 2 ≤ (cloud V S x y).card)
    (hu : (cloud V S x y).card ≤ (allDirs dir (cloud V S x y)).card) :
    2*S.card ≤ (allDirs d S).card + (cloud V S x y).card * loss p e S.card := by
  have he := (h.capacity hp hg hc).double hr hu
  rwa [sum_mass] at he

/-- A four- or six-point hyperfocused arc is the only possibility in this
range. In particular the residue characteristic must equal two. -/
theorem Drawing.cap_rigid (h : Drawing S x y d) (hp : Place V p e) (hg : Integral V S x y)
    (hc : Arc (cloud V S x y)) (hr : 3 ≤ (cloud V S x y).card)
    (hm : 3*(allDirs d S).card ≤ 5*S.card)
    (hl : 12*(((cloud V S x y).card-1)*loss p e S.card) < S.card) :
    p = 2 ∧ ((cloud V S x y).card = 4 ∨ (cloud V S x y).card = 6) ∧
      (allDirs dir (cloud V S x y)).card = (cloud V S x y).card-1 ∧
      ((cloud V S x y).card = 6 → (∃ w : V.residue, w^2+w+1 = 0) ∧
        ∀ a ∈ cloud V S x y,
          12*mass V S x y a ≤ 2*S.card + 15*loss p e S.card ∧
          2*S.card ≤ 12*mass V S x y a + 75*loss p e S.card) := by
  have hd := h.capacity hp hg hc
  have hm' := hm
  rw [← sum_mass V S x y] at hm'
  obtain ⟨hs,he⟩ := hd.rigid hr hm' (by rw [sum_mass]; exact hl)
  obtain ⟨ht,hw⟩ := hc.drawing.short_characteristic he.le hs
  refine ⟨V.two hp ht,hs,he,fun h₆ => ⟨hw h₆,?_⟩⟩
  intro a ha
  have hu := hd.six_upper h₆ hm' ha
  have hv := hd.six_lower h₆ hm' ha
  rw [sum_mass] at hu hv
  exact ⟨hu,hv⟩

/-- A uniform absolute-degree obstruction for an odd residue characteristic. -/
theorem Drawing.cap_degree [FiniteDimensional ℚ F] (h : Drawing S x y d) (hp : Place V p e)
    (hn : Normalized V) (hg : Integral V S x y) (hc : Arc (cloud V S x y))
    (hr : 3 ≤ (cloud V S x y).card) (hodd : p ≠ 2) (hm : 3*(allDirs d S).card ≤ 5*S.card)
    (j : ℕ) (hj : 24*(((cloud V S x y).card-1)*(2+j)) < 2^j) :
    S.card < 2^j * Module.finrank ℚ F := by
  by_contra! hx
  have he := hp.loss_dyadic hn hx
  have hh : 0 < S.card := by
    have hu : (cloud V S x y).card ≤ S.card := card_image_le
    omega
  apply hodd
  refine (h.cap_rigid hp hg hc hr hm ?_).1
  apply Nat.lt_of_mul_lt_mul_left
  calc
    2^j * (12*(((cloud V S x y).card-1)*loss p e S.card)) =
        12*(((cloud V S x y).card-1)*(2^j*loss p e S.card)) := by ring
    _ ≤ 12*(((cloud V S x y).card-1)*(2*((2+j)*S.card))) :=
      Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left _ he)
    _ = (24*(((cloud V S x y).card-1)*(2+j)))*S.card := by ring
    _ < 2^j*S.card := Nat.mul_lt_mul_of_pos_right hj hh

end Directions.MarkedSlope
