module

public import Addenda.Configurations.Bands28Hole

/-!
# Binary words for a missing direction class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

/-- The inessential parameter k is the size of the subgroup on the
positive side of the forbidden-product involution. -/
def decode (k : ℕ) (d : ℂ) (A : Finset ℂ) :=
  A ∪ (roots k \ A).image (d/·)

def encode (k : ℕ) (Y : Finset ℂ) := Y ∩ roots k

theorem pos_sub (hk : 0<k) (hx : x∈roots k) : x∈roots (2*k) := by
  rw [mem_roots (by omega),pow_mul',(mem_roots hk).mp hx,one_pow]

theorem back_pow (hk : 0<k) (hd : d^k=-1) (hx : x∈roots k) :
    (d/x)^k=-1 := by
  rw [div_pow,hd,(mem_roots hk).mp hx,div_one]

theorem halves (hk : 0<k) (hd : d^k=-1) (hx : x∈roots (2*k)) :
    x∈roots k ∨ d/x∈roots k := by
  have he : (x^k)^2=(1:ℂ)^2 := by
    rw [←pow_mul,mul_comm k,(mem_roots (by omega : 0<2*k)).mp hx,one_pow]
  rw [mem_roots hk,mem_roots hk,div_pow,hd]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp_right (fun h => by rw [h];norm_num)

theorem back_neg (hk : 0<k) (hd : d^k=-1) (hx : x∈roots k) : d/x∉roots k := by
  intro hh
  have he := (mem_roots hk).mp hh
  rw [back_pow hk hd hx] at he
  norm_num at he

theorem reflect_injective (hd : d≠0) : Function.Injective (d/·) := by
  intro a b h
  apply inv_injective
  change d/a=d/b at h
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  exact mul_left_cancel₀ hd h

theorem read_bit (hk : 0<k) (hd : d^k=-1) (hz : z∈roots k) :
    z∈decode k d X ↔ z∈X := by
  rw [decode,mem_union]
  refine or_iff_left ?_
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact back_neg hk hd (mem_sdiff.mp hx).1 hz

theorem encoded (hk : 0<k) (hd : d^k=-1) (hs : X⊆roots k) :
    encode k (decode k d X)=X := by
  ext z
  rw [encode,mem_inter]
  exact ⟨fun h => (read_bit hk hd h.2).mp h.1,fun h => ⟨mem_union_left _ h,hs h⟩⟩

theorem Choice.decoded (s : Choice Y k d) : decode k d (encode k Y)=Y := by
  have hk := s.positive
  have hd := unit_ne (roots_unit s.pos s.omitted)
  ext z
  constructor
  · intro hz
    rcases mem_union.mp hz with hz|hz
    · exact (mem_inter.mp hz).1
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact (s.toggle (pos_sub hk hx)).mpr fun h => hn (mem_inter.mpr ⟨h,hx⟩)
  intro hz
  rcases halves hk s.sign (s.sub hz) with h|h
  · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
  exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨h,fun he =>
    (s.toggle (s.sub hz)).mp (mem_inter.mp he).1 hz⟩,div_div_cancel₀ hd⟩)

theorem choosing (hk : 0<k) (hd : d^k=-1) (hs : X⊆roots k) :
    Choice (decode k d X) k d := by
  have hh := double_root hk hd
  have hp : 0<2*k := by omega
  have hn := unit_ne (roots_unit hp hh)
  have hi := reflect_injective hn
  have hf : Disjoint X ((roots k \ X).image (d/·)) := by
    refine disjoint_left.mpr fun z hz hh => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact back_neg hk hd (mem_sdiff.mp hx).1 (hs hz)
  refine ⟨hk,hh,?_,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact pos_sub hk (hs hz)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact double_root hk (back_pow hk hd (mem_sdiff.mp hx).1)
  · rw [decode,card_union_of_disjoint hf,card_image_of_injective _ hi,
        add_comm,card_sdiff_add_card_eq_card hs,card_roots hk]
  intro hz
  obtain ⟨u,hu,v,hv,he⟩ := mem_mul.mp hz
  have opp (a : ℂ) (ha : a∈decode k d X) : d/a∉decode k d X := by
    rcases mem_union.mp ha with ha|ha
    · intro hm
      rcases mem_union.mp hm with hm|hm
      · exact back_neg hk hd (hs ha) (hs hm)
      obtain ⟨t,ht,he⟩ := mem_image.mp hm
      exact (mem_sdiff.mp ht).2 ((hi he).symm ▸ ha)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    rw [div_div_cancel₀ hn,read_bit hk hd (mem_sdiff.mp ht).1]
    exact (mem_sdiff.mp ht).2
  have hv' : v≠0 := fun h => hn (by rw [←he,h,mul_zero])
  exact opp v hv (by rw [show d/v=u from (eq_div_iff hv').mpr he |>.symm];exact hu)

end Bands
end Directions
