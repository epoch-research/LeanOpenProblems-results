import Submission.Light.PLFlat

/-! # Compile static one- and two-cut states with zero forgotten non-key positions -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance flatCutFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
local instance flatCutProdDecEq {V : Type} : DecidableEq (V×V) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} {W : Foot T P} {D : Middle T} {h : T.lo<T.hi} {K t : ℕ} (A : Flat W D)

private lemma Flat.uniq {V : Type} {p q : W.dom→V} (eq : A.π p=A.π q) (rest : ∀ x∈W.dom, x∉A.Q → A.val p x=A.val q x) : p=q := by
  funext x; by_cases hx : x.val∈A.Q
  · have H := congrFun eq (⟨x,hx⟩:A.Q); simpa only [Flat.π,A.onDom _ x.prop] using H
  · simpa only [A.onDom _ x.prop] using rest x x.prop hx

/-- A static one-cut needs just the actual key and a connected projection. -/
lemma Flat.one (hk : 0<T.k) (u : ℕ) (z : A.Q) (hz : z.val∉D.X)
    (hu : Pos.hub u∈W.dom) (adj : Touch T z (.hub u)) (cover : ∀ x∈W.dom, x∉A.Q → x=.hub u)
    (cut : ∀ x∈D.M, x∈D.O → x=.hub u) (ct : W.f=(A.Q.card-1)+1) :
    Peel W h K (fun w S => Nonempty (OneState D W t (A.Q.card-1) 0 w S)) := by
  apply static_peel W (D.budget t); intro w S sub flex
  have B := backed hk sub; let key (r : Restr W w) := A.val r (.hub u)
  refine ⟨{ Q := A.Q→Fin w.n, π := A.π, key := key, port := fun q => q z, xs := A.xs, side := flipN (depth T z) w.b,
            hQ := A.qUpper B, mult := ?_, hat := ?_, adj := fun _ hr => A.adj B hr (A.sub z.prop) hu adj, shade := ?_, geom := ?_, restore := ?_ }⟩
  · intro j _ v _; rw [pow_zero]; apply card_le_one.mpr; intro p hp q hq
    obtain ⟨hp,hp'⟩ := mem_slice.mp hp; obtain ⟨hq,hq'⟩ := mem_slice.mp hq
    apply A.uniq ((mem_slice.mp hp).2.trans (mem_slice.mp hq).2.symm); intro x hx hn; rw [cover x hx hn]; exact hp'.trans hq'.symm
  · intro v; rw [add_zero,← ct]; apply le_trans _ (A.pinUpper B z (A.sub z.prop) v); apply card_le_card; intro p hp
    exact mem_slice.mpr ⟨(mem_slice.mp hp).1,(mem_slice.mp hp).2⟩
  · intro j hj; obtain ⟨p,hp,rfl⟩ := mem_image.mp hj; exact A.col B hp _ (A.sub z.prop)
  · intro j hj; have hh := A.geom B hj; exact ⟨hh.1,hh.2.1,by simpa only [mem_image] using hh.2.2 z hz⟩
  · intro r hr; exact A.restore hk flex hr (fun x hx ho => congrArg (A.val r) (cut x hx ho)) (fun x hx => (A.onQ _ (A.fixed hx)).symm)

lemma Flat.two (hk : 0<T.k) (u v : ℕ) (z y : A.Q) (hz : z.val∉D.X) (hy : y.val∉D.X) (ne : z.val≠y.val)
    (hu : Pos.hub u∈W.dom) (hv : Pos.hub v∈W.dom) (adjL : Touch T z (.hub u)) (adjR : Touch T y (.hub v))
    (cover : ∀ x∈W.dom, x∉A.Q → x=.hub u ∨ x=.hub v) (cut : ∀ x∈D.M, x∈D.O → x=.hub u ∨ x=.hub v) (ct : W.f=(A.Q.card-1)+2) :
    Peel W h K (fun w S => Nonempty (TwoState D W u t (A.Q.card-1) 0 w S)) := by
  apply static_peel W (D.budget t); intro w S sub flex
  have B := backed hk sub; let key (r : Restr W w) := (A.val r (.hub u),A.val r (.hub v))
  refine ⟨{ Q := A.Q→Fin w.n, π := A.π, key := key, z := fun q => q z, y := fun q => q y, xs := A.xs,
            leftSide := flipN (depth T z) w.b, rightSide := flipN (depth T y) w.b,
            hQ := A.qUpper B, mult := ?_, hatL := ?_, hatR := ?_, adj := fun _ hr => ⟨A.adj B hr (A.sub z.prop) hu adjL,A.adj B hr (A.sub y.prop) hv adjR⟩, shade := ?_, geom := ?_, restore := ?_ }⟩
  · intro j _ v _; rw [pow_zero]; apply card_le_one.mpr; intro p hp q hq
    obtain ⟨hp,hp'⟩ := mem_slice.mp hp; obtain ⟨hq,hq'⟩ := mem_slice.mp hq
    apply A.uniq ((mem_slice.mp hp).2.trans (mem_slice.mp hq).2.symm); intro x hx hn
    rcases cover x hx hn with rfl|rfl; exacts [congrArg Prod.fst (hp'.trans hq'.symm),congrArg Prod.snd (hp'.trans hq'.symm)]
  · intro v; rw [add_zero,← ct]; apply le_trans _ (A.pinUpper B z (A.sub z.prop) v); apply card_le_card; intro p hp
    exact mem_slice.mpr ⟨(mem_slice.mp hp).1,(mem_slice.mp hp).2⟩
  · intro v; rw [add_zero,← ct]; apply le_trans _ (A.pinUpper B y (A.sub y.prop) v); apply card_le_card; intro p hp
    exact mem_slice.mpr ⟨(mem_slice.mp hp).1,(mem_slice.mp hp).2⟩
  · intro j hj; obtain ⟨p,hp,rfl⟩ := mem_image.mp hj; exact ⟨A.col B hp _ (A.sub z.prop),A.col B hp _ (A.sub y.prop)⟩
  · intro j hj; have hh := A.geom B hj; obtain ⟨r,hr,rfl⟩ := mem_image.mp hj; exact ⟨hh.1,hh.2.1,by simpa only [mem_image] using hh.2.2 z hz,by simpa only [mem_image] using hh.2.2 y hy,fun e => ne (A.inj B hr (A.sub z.prop) (A.sub y.prop) e)⟩
  · intro r hr; apply A.restore hk flex hr _ (fun x hx => (A.onQ _ (A.fixed hx)).symm)
    intro x hx ho; split_ifs with he
    · exact congrArg (A.val r) he
    · exact congrArg (A.val r) ((cut x hx ho).resolve_left he)

end
end PP.PL
