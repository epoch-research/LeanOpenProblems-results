import Submission.PathBase

/-! Coordinates in a fixed endpoint fiber: a link records the two branch vertices and
its list of private vertices. Inserting the caps gives back the original list. -/
namespace Ex571.Light
open Finset
noncomputable section

variable {V : Type}

@[ext] structure Link (V : Type) where
  x : V
  mid : List V
  y : V

def Link.edge (q : Link V) : V × V := (q.x, q.y)
def Link.between (q : Link V) : List V := q.x :: (q.mid ++ [q.y])
def Link.path (q : Link V) (s t : V) : List V := s :: (q.between ++ [t])

@[simp] theorem Link.head_between (q : Link V) : q.between.head? = some q.x := rfl
@[simp] theorem Link.last_between (q : Link V) : q.between.getLast? = some q.y :=
  List.getLast?_concat (l := q.x :: q.mid)
@[simp] theorem Link.last_path (q : Link V) (s t : V) : (q.path s t).getLast? = some t :=
  List.getLast?_concat (l := s :: q.between)

theorem Link.between_injective : Function.Injective (Link.between (V := V)) := by
  intro q r e
  exact Link.ext (by simpa using congrArg List.head? e)
    (by simpa [Link.between] using congrArg (fun l : List V => l.tail.dropLast) e)
    (by simpa using congrArg List.getLast? e)

theorem Link.path_injective (s t : V) : Function.Injective (fun q : Link V => q.path s t) := by
  intro q r e
  exact Link.between_injective (by
    simpa [Link.path] using congrArg (fun l : List V => l.tail.dropLast) e)

private theorem exists_link {p : List V} {s t : V} (hlen : 4 ≤ p.length)
    (hs : p.head? = some s) (ht : p.getLast? = some t) : ∃ q : Link V, q.path s t = p := by
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp hs
  have hr : rest ≠ [] := by rintro rfl; simp at hlen
  rw [List.getLast?_cons_of_ne_nil hr] at ht
  obtain ⟨inside, rfl⟩ := List.getLast?_eq_some_iff.mp ht
  cases inside with
  | nil => simp at hlen
  | cons x l =>
    have hl : l ≠ [] := by rintro rfl; simp at hlen
    exact ⟨⟨x, l.dropLast, l.getLast hl⟩, by simp [Link.path, Link.between, List.dropLast_concat_getLast hl]⟩

/-- Pigeonhole the cap pair and express every list in that fiber in link coordinates. -/
theorem common_caps [Fintype V] {G : SimpleGraph V} {A : Finset (List V)} {k : ℕ}
    (hk : 1 ≤ k) (hA : A.Nonempty) (paths : Paths G (k+2) A) :
    ∃ (s t : V) (P : Finset (Link V)), A.card ≤ (Fintype.card V)^2 * P.card ∧
      ∀ q ∈ P, q.path s t ∈ A := by
  classical
  have hn (l : List V) (hl : l ∈ A) : l ≠ [] := by
    have := (paths l hl).1
    rintro rfl; simp at this
  obtain ⟨l, hl⟩ := hA
  let : Nonempty V := ⟨l.head (hn l hl)⟩
  let ends (p : List V) (e : V × V) := p.head? = some e.1 ∧ p.getLast? = some e.2
  obtain ⟨⟨s,t⟩, _, hmax⟩ := univ.exists_max_image (fun e : V × V => (Fiber A e.1 e.2).card)
    univ_nonempty
  have hcount : A.card * 1 ≤ (univ : Finset (V × V)).card * (Fiber A s t).card :=
    card_mul_le_card_mul ends (fun p hp => card_pos.mpr (by
      refine ⟨(p.head (hn p hp), p.getLast (hn p hp)), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact ⟨List.head?_eq_some_head _, List.getLast?_eq_some_getLast _⟩)) hmax
  let P := A.preimage (fun q : Link V => q.path s t) (Link.path_injective s t).injOn
  have hcover : Fiber A s t ⊆ P.image (fun q => q.path s t) := by
    intro p hp
    obtain ⟨hpA, hs, ht⟩ := mem_filter.mp hp
    have plen := (paths p hpA).1
    obtain ⟨q, rfl⟩ := exists_link (by omega) hs ht
    exact mem_image_of_mem _ (mem_preimage.mpr hpA)
  refine ⟨s, t, P, ?_, fun _ hq => (mem_preimage (f := fun q : Link V => q.path s t)).mp hq⟩
  have h := (card_le_card hcover).trans card_image_le
  exact (by simpa [pow_two] using hcount : A.card ≤ (Fintype.card V)^2 * (Fiber A s t).card).trans
    (Nat.mul_le_mul_left _ h)

/-- Consequences of being a simple ordered path, in link coordinates. -/
structure Valid (G : SimpleGraph V) (k : ℕ) (s t : V) (q : Link V) : Prop where
  len : q.mid.length = k-1
  nodup : q.between.Nodup
  avoid_s : s ∉ q.between
  avoid_t : t ∉ q.between
  st : s ≠ t
  leftAdj : G.Adj s q.x
  rightAdj : G.Adj t q.y
  chain : q.between.IsChain G.Adj

theorem valid_of_path {G : SimpleGraph V} {k : ℕ} {s t : V} {q : Link V}
    {A : Finset (List V)} (paths : Paths G (k+2) A) (hq : q.path s t ∈ A) : Valid G k s t q := by
  obtain ⟨hlen, hnd, hchain⟩ := paths _ hq
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_append'.mp h1.2
  have htail : (q.between ++ [t]).IsChain G.Adj := hchain.tail
  have hs : s ∉ q.between ∧ s ≠ t := by simpa using h1.1
  refine ⟨?_, h2.1, hs.1, fun ht => h2.2.2 ht (by simp), hs.2,
    (List.isChain_cons_cons.mp hchain).1, ?_, htail.left_of_append⟩
  · simp [Link.path, Link.between] at hlen; omega
  · exact ((List.isChain_append.mp htail).2.2 q.y (by simp) t (by simp)).symm

@[simp] theorem Link.x_mem (q : Link V) : q.x ∈ q.between := by simp [Link.between]
@[simp] theorem Link.y_mem (q : Link V) : q.y ∈ q.between := by simp [Link.between]
theorem Link.mid_mem {q : Link V} {v : V} (hv : v ∈ q.mid) : v ∈ q.between := by
  simp [Link.between, hv]

theorem Valid.mid_nodup {G : SimpleGraph V} {k : ℕ} {s t : V} {q : Link V}
    (h : Valid G k s t q) : q.mid.Nodup :=
  (List.nodup_append'.mp (List.nodup_cons.mp h.nodup).2).1

theorem Valid.distinct_roles {G : SimpleGraph V} {k : ℕ} {s t : V} {q : Link V}
    (h : Valid G k s t q) : q.x ≠ q.y ∧ ∀ v ∈ q.mid, v ≠ q.x ∧ v ≠ q.y := by
  obtain ⟨hx, hr⟩ := List.nodup_cons.mp h.nodup
  have hx' : q.x ∉ q.mid ∧ q.x ≠ q.y := by simpa using hx
  refine ⟨hx'.2, fun v hv => ⟨fun he => hx'.1 (he ▸ hv), ?_⟩⟩
  exact fun he => (List.nodup_append'.mp hr).2.2 hv (by simp [he])

end
end Ex571.Light
