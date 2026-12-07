import Std

/-!
A total model of the library's representations and their interpretations.
Tcmp is represented by dlg. Tbnd is split into genDone and genAwait so
Lean can check the mutual fold structurally. Thru is normalized to Await id
(the identity tag is not observable in this model). Tsel and the product
constructors carry explicit input projections to avoid dependent elimination.
Linear ownership, strictness and Haskell bottoms are outside the model.
-/
namespace NajmVerification

universe u v w
set_option linter.checkUnivs false in
abbrev Signature := Type u → Type u → Type v
abbrev Interpreter (p : Signature.{u,v}) (m : Type u → Type w) :=
  (a b : Type u) → p a b → a → m b

inductive Await (x : Type u) (y : Type v) where
  | done : y → Await x y
  | await : (x → y) → Await x y

def Await.run : Await x y → x → y
  | .done y, _ => y
  | .await f, x => f x

def Await.map (f : y → z) : Await x y → Await x z
  | .done y => .done (f y)
  | .await g => .await (f ∘ g)

-- Haskell's Thru is represented by the identity with no separate runtime tag.
def Await.thru : Await x x := .await id

@[simp] theorem Await.run_thru (e : x) : (Await.thru : Await x x).run e = e := rfl

@[simp] theorem Await.run_done (a : y) (e : x) : (Await.done a).run e = a := rfl
@[simp] theorem Await.run_await (f : x → y) (e : x) : (Await.await f).run e = f e := rfl
@[simp] theorem Await.run_map (f : y → z) (k : Await x y) (e : x) :
    (k.map f).run e = f (k.run e) := by cases k <;> rfl

mutual
  inductive Tara (p : Signature.{u,v}) : Type u → Type u → Type (max (u+1) v) where
    | tid : Tara p e e
    | leaf : p e a → Tara p e a
    | seq : Tara p e x → Tara p e a → Tara p e a
    | sel : (e → Sum b c) → Najm p b a → Najm p c a → Tara p e a
    | dlg : Tara p e x → Await x y → Tara p y a → Tara p e a
    | genDone : Tara p e x → Najm p e a → Tara p e a
    | genAwait : Tara p e x → (x → Najm p e a) → Tara p e a
    | qes : Tara p e a → Tara p e y → Tara p e a
    | zip : Tara p e x → Tara p e y → Tara p e (x × y)
    -- The input projections are explicit to avoid elimination on equalities of types.
    -- Product combinations instantiate them with Prod.fst and Prod.snd.
    | fst : (e → b) → (e → c) → Tara p b x → Tara p c y → Tara p e x
    | snd : (e → b) → (e → c) → Tara p b x → Tara p c y → Tara p e y
    | prd : (e → b) → (e → c) → Tara p b x → Tara p c y → Tara p e (x × y)

  inductive Najm (p : Signature.{u,v}) : Type u → Type u → Type (max (u+1) v) where
    | mk : Tara p e x → Await x a → Najm p e a
end

variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m]

mutual
  def Tara.collapse (run : Interpreter p m) (t : Tara p e a) (e₀ : e) : m a :=
    match t with
    | .tid => pure e₀
    | .leaf op => run _ _ op e₀
    | .seq t q => t.collapse run e₀ >>= fun _ => q.collapse run e₀
    | .dlg t h q => t.collapse run e₀ >>= fun x => q.collapse run (h.run x)
    | .genDone t n => t.collapse run e₀ >>= fun _ => n.collapse run e₀
    | .genAwait t k => t.collapse run e₀ >>= fun x => (k x).collapse run e₀
    | .sel choose l r => match choose e₀ with
      | .inl i => l.collapse run i
      | .inr i => r.collapse run i
    | .qes t q => t.collapse run e₀ >>= fun v => q.collapse run e₀ >>= fun _ => pure v
    | .zip t q => t.collapse run e₀ >>= fun x => q.collapse run e₀ >>= fun y => pure (x, y)
    | .fst l r t q => t.collapse run (l e₀) >>= fun x => q.collapse run (r e₀) >>= fun _ => pure x
    | .snd l r t q => t.collapse run (l e₀) >>= fun _ => q.collapse run (r e₀)
    | .prd l r t q => t.collapse run (l e₀) >>= fun x => q.collapse run (r e₀) >>= fun y => pure (x, y)
  termination_by structural t

  def Najm.collapse (run : Interpreter p m) (n : Najm p e a) (e₀ : e) : m a :=
    match n with
    | .mk t h => t.collapse run e₀ >>= fun x => pure (h.run x)
  termination_by structural n
end

attribute [simp] Tara.collapse.eq_1 Tara.collapse.eq_2 Tara.collapse.eq_3
  Tara.collapse.eq_4 Tara.collapse.eq_5 Tara.collapse.eq_6 Tara.collapse.eq_7 Tara.collapse.eq_8 Tara.collapse.eq_9 Tara.collapse.eq_10
  Tara.collapse.eq_11 Tara.collapse.eq_12 Najm.collapse.eq_1

variable (run : Interpreter p m)

def Tara.bind (t : Tara p e x) : Await x (Najm p e a) → Tara p e a
  | .done (.mk q h) => .dlg (.seq t q) h .tid
  | .await k => .genAwait t k

variable [LawfulMonad m]

@[simp] theorem Tara.collapse_bind (t : Tara p e x) (k : Await x (Najm p e a)) (e₀ : e) :
    (t.bind k).collapse run e₀ =
      (t.collapse run e₀ >>= fun x => (k.run x).collapse run e₀) := by
  cases k with
  | await => rfl
  | done n => cases n <;> simp [Tara.bind]

def Najm.ins (op : p e a) : Najm p e a := .mk (.leaf op) .thru
def Najm.mapIns (f : a → b) (op : p e a) : Najm p e b := .mk (.leaf op) (.await f)
def Najm.insConst (b₀ : b) (op : p e a) : Najm p e b := .mk (.leaf op) (.done b₀)
def Najm.pure (a₀ : a) : Najm p e a := .mk .tid (.done a₀)
def Najm.arr (f : e → a) : Najm p e a := .mk .tid (.await f)
def Najm.ask : Najm p e e := .mk .tid .thru

def Najm.map (f : a → b) : Najm p e a → Najm p e b
  | .mk t h => .mk t (h.map f)

def Najm.replace (b₀ : b) : Najm p e a → Najm p e b
  | .mk t _ => .mk t (.done b₀)

def Najm.bind : Najm p e a → (a → Najm p e b) → Najm p e b
  | .mk .tid (.done a₀), k => k a₀
  | .mk t (.done a₀), k =>
    match k a₀ with
    | .mk .tid (.done b₀) => .mk t (.done b₀)
    | n => .mk (t.bind (.done n)) .thru
  | .mk t (.await f), k => .mk (t.bind (.await (k ∘ f))) .thru

def Najm.comp : Najm p e a → Najm p a b → Najm p e b
  | n, .mk .tid (.done b₀) => n.replace b₀
  | n, .mk .tid (.await f) => n.map f
  | .mk t h, .mk q k => .mk (.dlg t h q) k

def Najm.local (f : d → e) : Najm p e a → Najm p d a
  | .mk .tid h => .mk .tid (match h with | .done a₀ => .done a₀ | .await g => .await (g ∘ f))
  | .mk q h => .mk (.dlg .tid (.await f) q) h

@[simp] theorem Najm.collapse_pure (a₀ : a) (e₀ : e) :
    (Najm.pure a₀ : Najm p e a).collapse run e₀ = Pure.pure a₀ := by simp [Najm.pure]
@[simp] theorem Najm.collapse_arr (f : e → a) (e₀ : e) :
    (Najm.arr f : Najm p e a).collapse run e₀ = Pure.pure (f e₀) := by simp [Najm.arr]

@[simp] theorem Najm.collapse_ask (input : e) :
    (Najm.ask : Najm p e e).collapse run input = Pure.pure input := by
  simp [Najm.ask]

@[simp] theorem Najm.collapse_map (f : a → b) (n : Najm p e a) (e₀ : e) :
    (n.map f).collapse run e₀ = (n.collapse run e₀ >>= fun a₀ => Pure.pure (f a₀)) := by
  cases n <;> simp [Najm.map]

@[simp] theorem Najm.collapse_replace (b₀ : b) (n : Najm p e a) (e₀ : e) :
    (n.replace b₀).collapse run e₀ = (n.collapse run e₀ >>= fun _ => Pure.pure b₀) := by
  cases n <;> simp [Najm.replace]

@[simp] theorem Najm.collapse_bind (n : Najm p e a) (k : a → Najm p e b) (e₀ : e) :
    (n.bind k).collapse run e₀ = (n.collapse run e₀ >>= fun a₀ => (k a₀).collapse run e₀) := by
  cases n with
  | mk t h =>
    cases t <;> cases h <;> simp [Najm.bind, bind_assoc]
    all_goals split <;> simp_all [bind_assoc]

@[simp] theorem Najm.collapse_comp (n : Najm p e a) (q : Najm p a b) (e₀ : e) :
    (n.comp q).collapse run e₀ = (n.collapse run e₀ >>= fun x => q.collapse run x) := by
  cases n with
  | mk t h =>
    cases q with
    | mk s k => cases s <;> cases k <;> simp [Najm.comp]

@[simp] theorem Najm.collapse_local (f : d → e) (n : Najm p e a) (d₀ : d) :
    (n.local f).collapse run d₀ = n.collapse run (f d₀) := by
  cases n with
  | mk t h => cases t <;> cases h <;> simp [Najm.local, Function.comp_def]

end NajmVerification




namespace NajmVerification
section Products
variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m] [LawfulMonad m]
variable (run : Interpreter p m)

inductive Await2 (x y : Type u) : Type u → Type (u+1) where
  | none : {z : Type u} → z → Await2 x y z
  | thruL : Await2 x y x
  | thruR : Await2 x y y
  | left : {z : Type u} → (x → z) → Await2 x y z
  | right : {z : Type u} → (y → z) → Await2 x y z
  | both : {z : Type u} → (x → y → z) → Await2 x y z

def Await2.eval : Await2 x y z → x → y → z
  | .none z, _, _ => z
  | .thruL, x, _ => x
  | .thruR, _, y => y
  | .left f, x, _ => f x
  | .right f, _, y => f y
  | .both f, x, y => f x y

def Await2.make (d : Await2 a b c) (g : Await x a) (h : Await y b) : Await2 x y c :=
  match d with
  | .none c => .none c
  | .thruL => match g with
    | .done a => .none a
    | .await f => .left f
  | .thruR => match h with
    | .done b => .none b
    | .await f => .right f
  | .left f => match g with
    | .done a => .none (f a)
    | .await k => .left (f ∘ k)
  | .right f => match h with
    | .done b => .none (f b)
    | .await k => .right (f ∘ k)
  | .both f => match g, h with
    | .done a, .done b => .none (f a b)
    | .done a, .await k => .right (fun y => f a (k y))
    | .await k, .done b => .left (fun x => f (k x) b)
    | .await k, .await l => .both (fun x y => f (k x) (l y))

@[simp↓] theorem Await2.eval_make (d : Await2 a b c) (g : Await x a) (h : Await y b)
    (x₀ : x) (y₀ : y) : (Await2.make d g h).eval x₀ y₀ = d.eval (g.run x₀) (h.run y₀) := by
  cases d <;> cases g <;> cases h <;> rfl

inductive Slot (p : Signature.{u,v}) (e a : Type u) where
  | mk : Tara p e x → Tara p e y → Await2 x y a → Slot p e a

-- fromPair chooses the tree which retains only the demanded result(s).
def fromPair (l : Tara p e x) (r : Tara p e y) (both : Tara p e (x × y)) :
    Await2 x y a → Najm p e a
  | .none a₀ => .mk r (.done a₀)
  | .thruL => .mk l .thru
  | .thruR => .mk r .thru
  | .left f => .mk l (.await f)
  | .right f => .mk r (.await f)
  | .both f => .mk both (.await (Function.uncurry f))

def Slot.lower : Slot p e a → Najm p e a
  | .mk t q k => fromPair (.qes t q) (.seq t q) (.zip t q) k

@[simp] theorem Slot.collapse_lower (t : Tara p e x) (q : Tara p e y)
    (d : Await2 x y a) (e₀ : e) :
    (Slot.mk t q d).lower.collapse run e₀ =
      (t.collapse run e₀ >>= fun x₀ => q.collapse run e₀ >>= fun y₀ => pure (d.eval x₀ y₀)) := by
  cases d <;> simp [Slot.lower, fromPair, Await2.eval, Function.uncurry]

def Await.zip (f : a → b → c) (g : Await e a) (h : Await e b) : Await e c :=
  match g, h with
  | .done a₀, .done b₀ => .done (f a₀ b₀)
  | _, _ => .await (fun e₀ => f (g.run e₀) (h.run e₀))

@[simp] theorem Await.run_zip (f : a → b → c) (g : Await e a) (h : Await e b) (e₀ : e) :
    (g.zip f h).run e₀ = f (g.run e₀) (h.run e₀) := by cases g <;> cases h <;> rfl

def Najm.lift2 (f : a → b → c) : Najm p e a → Najm p e b → Najm p e c
  | .mk .tid g, .mk .tid h => .mk .tid (g.zip f h)
  | .mk .tid (.done a₀), n => n.map (f a₀)
  | n, .mk .tid (.done b₀) => n.map (fun a₀ => f a₀ b₀)
  | .mk .tid g, .mk q (.done b₀) => .mk (.seq q .tid) (.await (fun e₀ => f (g.run e₀) b₀))
  | .mk t (.done a₀), .mk .tid h => .mk (.seq t .tid) (.await (fun e₀ => f a₀ (h.run e₀)))
  | .mk t g, .mk q h => (Slot.mk t q (Await2.make (.both f) g h)).lower

@[simp] theorem Najm.collapse_lift2 (f : a → b → c) (n : Najm p e a) (q : Najm p e b) (e₀ : e) :
    (Najm.lift2 f n q).collapse run e₀ =
      (n.collapse run e₀ >>= fun a₀ => q.collapse run e₀ >>= fun b₀ => Pure.pure (f a₀ b₀)) := by
  cases n with
  | mk t g =>
    cases q with
    | mk s h => cases t <;> cases s <;> cases g <;> cases h <;>
        simp [Najm.lift2, Await2.eval, bind_assoc]

def Najm.seqRight : Najm p e a → Najm p e b → Najm p e b
  | .mk .tid _, n => n
  | n, .mk .tid (.done b₀) => n.replace b₀
  | .mk t g, .mk q h => (Slot.mk t q (Await2.make .thruR g h)).lower

def Najm.seqLeft : Najm p e a → Najm p e b → Najm p e a
  | n, .mk .tid _ => n
  | .mk .tid (.done a₀), n => n.replace a₀
  | .mk t g, .mk q h => (Slot.mk t q (Await2.make .thruL g h)).lower

@[simp] theorem Najm.collapse_seqRight (n : Najm p e a) (q : Najm p e b) (e₀ : e) :
    (n.seqRight q).collapse run e₀ = (n.collapse run e₀ >>= fun _ => q.collapse run e₀) := by
  cases n with
  | mk t g =>
    cases q with
    | mk s h => cases t <;> cases s <;> cases h <;>
        simp [Najm.seqRight, Await2.eval, bind_assoc]

@[simp] theorem Najm.collapse_seqLeft (n : Najm p e a) (q : Najm p e b) (e₀ : e) :
    (n.seqLeft q).collapse run e₀ =
      (n.collapse run e₀ >>= fun a₀ => q.collapse run e₀ >>= fun _ => Pure.pure a₀) := by
  cases n with
  | mk t g =>
    cases q with
    | mk s h => cases t <;> cases s <;> cases g <;>
        simp [Najm.seqLeft, Await2.eval, bind_assoc]

def Najm.ap {a b : Type u} (f : Najm p e (a → b)) (n : Najm p e a) := Najm.lift2 (fun g x => g x) f n
def Najm.fanout (n : Najm p e a) (q : Najm p e b) := Najm.lift2 Prod.mk n q
def Najm.lmap (f : d → e) (n : Najm p e a) := n.local f
def Najm.rmap (f : a → b) (n : Najm p e a) := n.map f
def Najm.dimap (f : d → e) (g : a → b) (n : Najm p e a) := (n.local f).map g

def Await.par (f : Await x a) (g : Await y b) : Await (x × y) (a × b) :=
  match f, g with
  | .done a₀, .done b₀ => .done (a₀, b₀)
  | _, _ => .await (fun xy => (f.run xy.1, g.run xy.2))

@[simp] theorem Await.run_par (f : Await x a) (g : Await y b) (xy : x × y) :
    (f.par g).run xy = (f.run xy.1, g.run xy.2) := by cases f <;> cases g <;> rfl

def lowerProduct (t : Tara p e x) (q : Tara p d y) (k : Await2 x y a) : Najm p (e × d) a :=
  fromPair (.fst Prod.fst Prod.snd t q) (.snd Prod.fst Prod.snd t q)
    (.prd Prod.fst Prod.snd t q) k

@[simp] theorem collapse_lowerProduct (t : Tara p e x) (q : Tara p d y)
    (k : Await2 x y a) (ed : e × d) :
    (lowerProduct t q k).collapse run ed =
      (t.collapse run ed.1 >>= fun x₀ => q.collapse run ed.2 >>= fun y₀ => Pure.pure (k.eval x₀ y₀)) := by
  cases k <;> simp [lowerProduct, fromPair, Await2.eval, Function.uncurry]

def Najm.par : Najm p e a → Najm p d b → Najm p (e × d) (a × b)
  | .mk .tid f, .mk .tid g => .mk .tid (f.par g)
  | .mk t f, .mk q g => lowerProduct t q (Await2.make (.both Prod.mk) f g)

@[simp] theorem Najm.collapse_par (n : Najm p e a) (q : Najm p d b) (ed : e × d) :
    (n.par q).collapse run ed =
      (n.collapse run ed.1 >>= fun a₀ => q.collapse run ed.2 >>= fun b₀ => Pure.pure (a₀, b₀)) := by
  cases n with
  | mk t f =>
    cases q with
    | mk s g => cases t <;> cases s <;> cases f <;> cases g <;>
        simp [Najm.par, Await2.eval, bind_assoc]

def Najm.first {e a d : Type u} : Najm p e a → Najm p (e × d) (a × d)
  | .mk .tid f => .mk .tid (f.par .thru)
  | .mk t (.done a₀) => .mk (.snd Prod.fst Prod.snd t .tid) (.await (Prod.mk a₀))
  | .mk t f => .mk (.prd Prod.fst Prod.snd t .tid) (f.par .thru)

def Najm.second {e a d : Type u} : Najm p e a → Najm p (d × e) (d × a)
  | .mk .tid f => .mk .tid ((.thru : Await d d).par f)
  | .mk t (.done a₀) => .mk (.fst Prod.fst Prod.snd .tid t) (.await (fun d₀ => (d₀, a₀)))
  | .mk t f => .mk (.prd Prod.fst Prod.snd .tid t) ((.thru : Await d d).par f)

@[simp] theorem Najm.collapse_first (n : Najm p e a) (ed : e × d) :
    n.first.collapse run ed = (n.collapse run ed.1 >>= fun a₀ => Pure.pure (a₀, ed.2)) := by
  cases n with
  | mk t f => cases t <;> cases f <;> simp [Najm.first]

@[simp] theorem Najm.collapse_second (n : Najm p e a) (de : d × e) :
    n.second.collapse run de = (n.collapse run de.2 >>= fun a₀ => Pure.pure (de.1, a₀)) := by
  cases n with
  | mk t f => cases t <;> cases f <;> simp [Najm.second]

/-- Exact runtime tags for Await at a single universe. The main model erases
Thru to the identity function because its continuation fields cross universes. -/
inductive AwaitTag (x : Type u) : Type u → Type (u+1) where
  | thru : AwaitTag x x
  | done : {y : Type u} → y → AwaitTag x y
  | await : {y : Type u} → (x → y) → AwaitTag x y

def AwaitTag.erase : AwaitTag x y → Await x y
  | .thru => .thru
  | .done value => .done value
  | .await f => .await f

def AwaitTag.eval (tag : AwaitTag x y) (input : x) : y := tag.erase.run input

/-- Exact mkAwait2, including the preservation of ThruL/ThruR. -/
def Await2.makeTagged (d : Await2 a b c) (g : AwaitTag x a) (h : AwaitTag y b) : Await2 x y c :=
  match d with
  | .none value => .none value
  | .thruL => match g with
    | .thru => .thruL
    | .done value => .none value
    | .await f => .left f
  | .thruR => match h with
    | .thru => .thruR
    | .done value => .none value
    | .await f => .right f
  | .left f => match g with
    | .thru => .left f
    | .done value => .none (f value)
    | .await k => .left (f ∘ k)
  | .right f => match h with
    | .thru => .right f
    | .done value => .none (f value)
    | .await k => .right (f ∘ k)
  | .both f => match g, h with
    | .done l, .done r => .none (f l r)
    | .done l, h => .right (fun y => f l (h.eval y))
    | g, .done r => .left (fun x => f (g.eval x) r)
    | g, h => .both (fun x y => f (g.eval x) (h.eval y))

@[simp] theorem Await2.eval_makeTagged (d : Await2 a b c)
    (g : AwaitTag x a) (h : AwaitTag y b) (l : x) (r : y) :
    (d.makeTagged g h).eval l r = d.eval (g.eval l) (h.eval r) := by
  cases d <;> cases g <;> cases h <;> rfl

theorem Await2.makeTagged_sound (d : Await2 a b c)
    (g : AwaitTag x a) (h : AwaitTag y b) (l : x) (r : y) :
    (d.makeTagged g h).eval l r = (d.make g.erase h.erase).eval l r := by
  simp [AwaitTag.eval]

theorem Slot.collapse_makeTagged (t : Tara p e x) (q : Tara p e y)
    (d : Await2 a b c) (g : AwaitTag x a) (h : AwaitTag y b) (input : e) :
    (Slot.mk t q (d.makeTagged g h)).lower.collapse run input =
      (t.collapse run input >>= fun l => q.collapse run input >>= fun r =>
        pure (d.eval (g.eval l) (h.eval r))) := by
  simp

end Products
end NajmVerification


namespace NajmVerification
section Choice

variable {p : Type u → Type u → Type v}
variable {m : Type u → Type w} [Monad m] [LawfulMonad m]
variable {b c d e x y : Type u}

def Await.fanin (a : Await b d) (b' : Await c d) : Await (Sum b c) d :=
  .await (Sum.elim a.run b'.run)

def Await.split (a : Await b d) (b' : Await c e) : Await (Sum b c) (Sum d e) :=
  Await.fanin (a.map Sum.inl) (b'.map Sum.inr)

def Najm.fanin : Najm p b d → Najm p c d → Najm p (Sum b c) d
  | .mk .tid a, .mk .tid b' => .mk .tid (a.fanin b')
  | l, r => .mk (.sel id l r) .thru

def Najm.split : Najm p b d → Najm p c e → Najm p (Sum b c) (Sum d e)
  | .mk .tid a, .mk .tid b' => .mk .tid (a.split b')
  | l, r => .mk (.sel id (l.map Sum.inl) (r.map Sum.inr)) .thru

def Najm.left : Najm p b d → Najm p (Sum b c) (Sum d c)
  | .mk .tid a => .mk .tid (a.split .thru)
  | l => .mk (.sel id (l.map Sum.inl) (.mk .tid (.await Sum.inr))) .thru

def Najm.right : Najm p b d → Najm p (Sum c b) (Sum c d)
  | .mk .tid a => .mk .tid ((.thru : Await c c).split a)
  | r => .mk (.sel id (.mk .tid (.await Sum.inl)) (r.map Sum.inr)) .thru

theorem Najm.collapse_fanin (run : Interpreter p m)
    (a : Najm p b d) (b' : Najm p c d) (i : Sum b c) :
    (a.fanin b').collapse run i = Sum.elim (a.collapse run) (b'.collapse run) i := by
  cases a with
  | mk t f =>
    cases b' with
    | mk q g =>
      cases t <;> cases q <;> cases i <;>
        simp [Najm.fanin, Await.fanin]

theorem Najm.collapse_split (run : Interpreter p m)
    (a : Najm p b d) (b' : Najm p c e) (i : Sum b c) :
    (a.split b').collapse run i =
      Sum.elim (fun v => a.collapse run v >>= fun z => Pure.pure (Sum.inl z))
        (fun v => b'.collapse run v >>= fun z => Pure.pure (Sum.inr z)) i := by
  cases a with
  | mk t f =>
    cases b' with
    | mk q g =>
      cases t <;> cases q <;> cases i <;>
        simp [Najm.split, Await.split, Await.fanin]

theorem Najm.collapse_left (run : Interpreter p m) (a : Najm p b d) (i : Sum b c) :
    (a.left).collapse run i =
      Sum.elim (fun v => a.collapse run v >>= fun z => Pure.pure (Sum.inl z))
        (fun v => Pure.pure (Sum.inr v)) i := by
  cases a with
  | mk t f =>
    cases t <;> cases i <;>
      simp [Najm.left, Await.split, Await.fanin]

theorem Najm.collapse_right (run : Interpreter p m) (a : Najm p b d) (i : Sum c b) :
    (a.right).collapse run i =
      Sum.elim (fun v => Pure.pure (Sum.inl v))
        (fun v => a.collapse run v >>= fun z => Pure.pure (Sum.inr z)) i := by
  cases a with
  | mk t f =>
    cases t <;> cases i <;>
      simp [Najm.right, Await.split, Await.fanin]

end Choice

end NajmVerification

namespace NajmVerification.Semantics

universe u v
variable {m : Type u → Type v} [Monad m] [LawfulMonad m]
variable {a b c d e j : Type u}

/-- The independent function model, with Reader bind and Kleisli composition. -/
abbrev Model (m : Type u → Type v) (a b : Type u) := a → m b

def arr (f : a → b) : Model m a b := fun x => pure (f x)
def compose (f : Model m a b) (g : Model m b c) : Model m a c :=
  fun x => f x >>= fun y => g y
def bindReader (f : Model m e a) (g : a → Model m e b) : Model m e b :=
  fun x => f x >>= fun y => g y x
def dimap (f : c → a) (g : b → d) (t : Model m a b) : Model m c d :=
  fun x => g <$> t (f x)
def localReader (f : c → a) (t : Model m a b) : Model m c b := t ∘ f
def first (f : Model m a b) : Model m (a × c) (b × c) :=
  fun (x, z) => f x >>= fun y => pure (y, z)
def second (f : Model m a b) : Model m (c × a) (c × b) :=
  fun (z, x) => f x >>= fun y => pure (z, y)
def fanout (f : Model m a b) (g : Model m a c) : Model m a (b × c) :=
  fun x => f x >>= fun y => g x >>= fun z => pure (y, z)
def split (f : Model m a c) (g : Model m b d) : Model m (a × b) (c × d) :=
  fun (x, y) => f x >>= fun z => g y >>= fun w => pure (z, w)
def merge (f : Model m a c) (g : Model m b c) : Model m (Sum a b) c :=
  Sum.elim f g
def left (f : Model m a b) : Model m (Sum a c) (Sum b c) :=
  Sum.elim (fun x => f x >>= fun y => pure (.inl y)) (pure ∘ Sum.inr)
def right (f : Model m a b) : Model m (Sum c a) (Sum c b) :=
  Sum.elim (pure ∘ Sum.inl) (fun x => f x >>= fun y => pure (.inr y))
def choose (f : Model m a c) (g : Model m b d) : Model m (Sum a b) (Sum c d) :=
  merge (compose f (arr Sum.inl)) (compose g (arr Sum.inr))


theorem compose_id (f : Model m a b) : compose f (arr id) = f := by
  funext x
  simp [compose, arr]

theorem id_compose (f : Model m a b) : compose (arr id) f = f := by
  funext x
  simp [compose, arr]

theorem compose_assoc (f : Model m a b) (g : Model m b c) (h : Model m c d) :
    compose (compose f g) h = compose f (compose g h) := by
  funext x
  simp [compose, bind_assoc]

theorem reader_pure_bind (x : a) (k : a → Model m e b) :
    bindReader (fun _ => pure x) k = k x := by
  funext e
  simp [bindReader]

theorem reader_bind_pure (t : Model m e a) :
    bindReader t (fun x _ => pure x) = t := by
  funext e
  simp [bindReader]

theorem reader_bind_assoc (t : Model m e a) (f : a → Model m e b)
    (g : b → Model m e c) :
    bindReader (bindReader t f) g = bindReader t (fun x => bindReader (f x) g) := by
  funext e
  simp [bindReader, bind_assoc]

omit [LawfulMonad m] in
theorem local_ask (f : e → a) : localReader f (arr id : Model m a a) = arr f := rfl
omit [Monad m] [LawfulMonad m] in
theorem local_id (t : Model m e a) : localReader id t = t := rfl
omit [Monad m] [LawfulMonad m] in
theorem local_comp (f : e → a) (g : a → b) (t : Model m b c) :
    localReader f (localReader g t) = localReader (g ∘ f) t := rfl

omit [LawfulMonad m] in
theorem local_pure (f : e → a) (x : b) :
    localReader f (fun _ => pure x : Model m a b) = fun _ => pure x := rfl

omit [LawfulMonad m] in
theorem local_bind (f : e → a) (t : Model m a b) (k : b → Model m a c) :
    localReader f (bindReader t k) =
      bindReader (localReader f t) (fun b => localReader f (k b)) := rfl

theorem ask_bind (k : e → Model m e a) :
    bindReader (arr id) k = fun x => k x x := by
  funext e
  simp [bindReader, arr]

theorem dimap_id (t : Model m a b) : dimap id id t = t := by
  funext x
  simp [dimap]

theorem dimap_comp (f : c → a) (g : b → d) (h : e → c) (k : d → j)
    (t : Model m a b) :
    dimap h k (dimap f g t) = dimap (f ∘ h) (k ∘ g) t := by
  funext x
  simp [dimap, Function.comp_def]

theorem arr_comp (f : a → b) (g : b → c) :
    compose (arr f : Model m a b) (arr g) = arr (g ∘ f) := by
  funext x
  simp [compose, arr]

theorem first_arr (f : a → b) :
    first (c := c) (arr f : Model m a b) = arr (fun (x, z) => (f x, z)) := by
  funext x
  rcases x with ⟨x, z⟩
  simp [first, arr]

theorem first_comp (f : Model m a b) (g : Model m b c) :
    first (c := d) (compose f g) = compose (first f) (first g) := by
  funext x
  rcases x with ⟨x, z⟩
  simp [first, compose]

theorem first_fst (f : Model m a b) :
    compose (first (c := c) f) (arr Prod.fst) = compose (arr Prod.fst) f := by
  funext x
  rcases x with ⟨x, z⟩
  simp [first, compose, arr]

theorem first_natural (f : Model m a b) (g : c → d) :
    compose (first f) (arr (fun (x, y) => (x, g y))) =
      compose (arr (fun (x, y) => (x, g y))) (first f) := by
  funext x
  rcases x with ⟨x, z⟩
  simp [first, compose, arr]

theorem first_assoc (f : Model m a b) :
    compose (first (c := d) (first (c := c) f)) (arr (fun ((x, y), z) => (x, y, z))) =
      compose (arr (fun ((x, y), z) => (x, y, z))) (first f) := by
  funext x
  rcases x with ⟨⟨x, y⟩, z⟩
  simp [first, compose, arr]

theorem first_dimap (f : c → a) (g : b → d) (t : Model m a b) :
    first (c := e) (dimap f g t) =
      dimap (fun (x, z) => (f x, z)) (fun (y, z) => (g y, z)) (first t) := by
  funext x
  rcases x with ⟨x, z⟩
  simp [first, dimap, ← bind_pure_comp, bind_assoc]

theorem second_swap (f : Model m a b) :
    second (c := c) f = dimap (Prod.swap : c × a → a × c) (Prod.swap : b × c → c × b) (first f) := by
  funext x
  rcases x with ⟨z, x⟩
  simp [first, second, dimap, ← bind_pure_comp, bind_assoc]

theorem split_first_second (f : Model m a c) (g : Model m b d) :
    split f g = compose (first f) (second g) := by
  funext x
  rcases x with ⟨x, y⟩
  simp [split, compose, first, second]

theorem fanout_split (f : Model m a b) (g : Model m a c) :
    fanout f g = compose (arr (fun (x : a) => (x, x))) (split f g) := by
  funext x
  simp [fanout, compose, arr, split]

theorem left_arr (f : a → b) :
    left (c := c) (arr f : Model m a b) = arr (Sum.map f id) := by
  funext x
  cases x <;> simp [left, arr, Sum.elim, Sum.map]

theorem left_comp (f : Model m a b) (g : Model m b c) :
    left (c := d) (compose f g) = compose (left f) (left g) := by
  funext x
  cases x <;> simp [left, compose, Sum.elim]

theorem left_inl (f : Model m a b) :
    compose (arr (Sum.inl : a → Sum a c)) (left f) = compose f (arr Sum.inl) := by
  funext x
  simp [left, compose, arr, Sum.elim]

theorem left_natural (f : Model m a b) (g : c → d) :
    compose (left f) (arr (Sum.map id g)) =
      compose (arr (Sum.map id g)) (left f) := by
  funext x
  cases x <;> simp [left, compose, arr, Sum.elim, Sum.map]

def sumAssoc : Sum (Sum a b) c → Sum a (Sum b c)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

theorem left_assoc (f : Model m a b) :
    compose (left (c := d) (left (c := c) f)) (arr sumAssoc) =
      compose (arr sumAssoc) (left f) := by
  funext x
  rcases x with (x | z) <;> try rcases x with (x | y)
  all_goals simp [left, compose, arr, sumAssoc, Sum.elim]

theorem left_dimap (f : c → a) (g : b → d) (t : Model m a b) :
    left (c := e) (dimap f g t) =
      dimap (Sum.map f id) (Sum.map g id) (left t) := by
  funext x
  cases x <;>
    simp [left, dimap, Sum.elim, Sum.map, Function.comp_def, ← bind_pure_comp, bind_assoc]

theorem right_swap (f : Model m a b) :
    right (c := c) f = dimap (Sum.swap : Sum c a → Sum a c) (Sum.swap : Sum b c → Sum c b) (left f) := by
  funext x
  cases x <;>
    simp [left, right, dimap, Sum.elim, Sum.swap, ← bind_pure_comp, bind_assoc]

theorem choose_left_right (f : Model m a c) (g : Model m b d) :
    choose f g = compose (left f) (right g) := by
  funext x
  cases x <;>
    simp [choose, merge, left, right, compose, arr, Sum.elim]

theorem merge_choose (f : Model m a c) (g : Model m b c) :
    merge f g = compose (choose f g) (arr (Sum.elim id id)) := by
  funext x
  cases x <;> simp [merge, choose, compose, arr, Sum.elim]

section Apply
variable {n : Type u → Type u} [Monad n] [LawfulMonad n]

def app : Model n (Model n a b × a) b := fun (f, x) => f x

theorem app_beta (f : Model n a b) :
    compose (arr (fun (x : a) => (f, x))) app = f := by
  funext x
  simp [compose, arr, app]

theorem app_natural (f : b → a) :
    compose (arr (fun ((k, x) : Model n a c × b) => (compose (arr f) k, x))) app =
      compose (arr (fun ((k, x) : Model n a c × b) => (k, f x))) app := by
  funext x
  rcases x with ⟨k, x⟩
  simp [compose, arr, app]

theorem app_output (f : Model n b c) :
    compose (arr (fun ((k, x) : Model n a b × a) => (compose k f, x))) app =
      compose (app : Model n (Model n a b × a) b) f := by
  funext x
  rcases x with ⟨k, x⟩
  simp [compose, arr, app]

end Apply
/-- A traversal is polymorphic in its target applicative.  Naturality is an
    explicit assumption on such a function in Lean; the type alone cannot
    provide Haskell-style parametricity. -/
abbrev Traversal (a b c d : Type u) :=
  (f : Type u → Type v) → [Applicative f] → (a → f b) → c → f d

def wander (w : Traversal.{u,v} a b c d) (f : Model m a b) : Model m c d :=
  w m f

omit [LawfulMonad m] in
theorem wander_identity (f : Model m a b) :
    wander (fun _ _ k => k) f = f := rfl

omit [LawfulMonad m] in
theorem wander_compose (w : Traversal.{u,v} a b c d)
    (z : Traversal.{u,v} e j a b) (f : Model m e j) :
    wander w (wander z f) = wander (fun F _ k => w F (z F k)) f := rfl

omit [LawfulMonad m] in
theorem wander_dimap (w : Traversal.{u,v} a b c d)
    (f : Model m a b) (pre : e → c) (post : d → j) :
    dimap pre post (wander w f) =
      wander (fun F _ k x => post <$> w F k (pre x)) f := rfl

theorem wander_first (f : Model m a b) :
    wander (fun _ _ k (x, z) => (fun y => (y, z)) <$> k x) f =
      first (c := c) f := by
  funext x
  rcases x with ⟨x, z⟩
  simp [wander, first, ← bind_pure_comp]

end NajmVerification.Semantics





namespace NajmVerification
section RemainingCombinators
variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m] [LawfulMonad m]
variable (run : Interpreter p m)

inductive Kesan (p : Signature.{u,v}) (e : Type u) where
  | mk : Tara p e x → Kesan p e

def Najm.toKesan : Najm p e a → Kesan p e
  | .mk t _ => .mk t

def Kesan.toNajm : Kesan p e → Najm p e PUnit
  | .mk t => .mk t (.done PUnit.unit)

@[simp] theorem Kesan.toNajm_toKesan (t : Kesan p e) :
    t.toNajm.toKesan = t := by
  cases t <;> rfl

def Kesan.empty : Kesan p e := .mk .tid

def Kesan.append : Kesan p e → Kesan p e → Kesan p e
  | .mk .tid, q => q
  | t, .mk .tid => t
  | .mk t, .mk q => .mk (.seq t q)

def Kesan.contramap (f : d → e) : Kesan p e → Kesan p d
  | .mk t => .mk (.dlg .tid (.await f) t)

def Kesan.replaceInput (input : e) : Kesan p e → Kesan p d
  | .mk t => .mk (.dlg .tid (.done input) t)

def Kesan.collapse (run : Interpreter p m) (t : Kesan p e) : e → m PUnit :=
  t.toNajm.collapse run

@[simp] theorem Kesan.collapse_empty (input : e) :
    (Kesan.empty : Kesan p e).collapse run input = pure PUnit.unit := by
  simp [Kesan.collapse, Kesan.empty, Kesan.toNajm]

@[simp] theorem Kesan.collapse_toKesan (n : Najm p e a) (input : e) :
    n.toKesan.collapse run input = (n.collapse run input >>= fun _ => pure PUnit.unit) := by
  cases n <;> simp [Kesan.collapse, Najm.toKesan, Kesan.toNajm]

@[simp] theorem Kesan.collapse_append (t q : Kesan p e) (input : e) :
    (t.append q).collapse run input =
      (t.collapse run input >>= fun _ => q.collapse run input) := by
  cases t with
  | mk t => cases q with
    | mk q => cases t <;> cases q <;> simp [Kesan.collapse, Kesan.append, Kesan.toNajm, bind_assoc]

@[simp] theorem Kesan.collapse_contramap (f : d → e) (t : Kesan p e) (input : d) :
    (t.contramap f).collapse run input = t.collapse run (f input) := by
  cases t <;> simp [Kesan.collapse, Kesan.contramap, Kesan.toNajm, Await.run]

@[simp] theorem Kesan.collapse_replaceInput (value : e) (t : Kesan p e) (input : d) :
    (t.replaceInput (d := d) value).collapse run input = t.collapse run value := by
  cases t <;> simp [Kesan.collapse, Kesan.replaceInput, Kesan.toNajm, Await.run]

theorem Kesan.append_assoc (t q r : Kesan p e) :
    (t.append q |>.append r).collapse run = (t.append (q.append r)).collapse run := by
  funext input; simp [bind_assoc]

theorem Kesan.empty_append (t : Kesan p e) :
    (Kesan.empty.append t).collapse run = t.collapse run := by
  funext input; simp

theorem Kesan.append_empty (t : Kesan p e) :
    (t.append Kesan.empty).collapse run = t.collapse run := by
  funext input
  simp only [Kesan.collapse_append, Kesan.collapse_empty]
  have h : (fun _ : PUnit => (pure PUnit.unit : m PUnit)) = Pure.pure := by
    funext x; cases x; rfl
  rw [h, bind_pure]

theorem Kesan.contramap_id (t : Kesan p e) :
    (t.contramap id).collapse run = t.collapse run := by
  funext input; simp

theorem Kesan.contramap_comp (f : d → e) (g : c → d) (t : Kesan p e) :
    ((t.contramap f).contramap g).collapse run = (t.contramap (f ∘ g)).collapse run := by
  funext input; simp

structure Asar (p : Signature.{u,v}) where
  toKesan : Kesan p PUnit

def Kesan.toAsar (t : Kesan p PUnit) : Asar p := ⟨t⟩

def Najm.toAsar (n : Najm p PUnit a) : Asar p := n.toKesan.toAsar

def Asar.toNajm (t : Asar p) : Najm p PUnit PUnit := t.toKesan.toNajm

def Asar.empty : Asar p := ⟨Kesan.empty⟩

def Asar.append (t q : Asar p) : Asar p := ⟨t.toKesan.append q.toKesan⟩

def Asar.collapse (run : Interpreter p m) (t : Asar p) : m PUnit :=
  t.toKesan.collapse run PUnit.unit

@[simp] theorem Asar.collapse_empty :
    (Asar.empty : Asar p).collapse run = pure PUnit.unit := by
  simp [Asar.collapse, Asar.empty]

@[simp] theorem Asar.collapse_toAsar (n : Najm p PUnit a) :
    n.toAsar.collapse run = (n.collapse run PUnit.unit >>= fun _ => pure PUnit.unit) := by
  simp [Asar.collapse, Najm.toAsar, Kesan.toAsar]

@[simp] theorem Asar.collapse_append (t q : Asar p) :
    (t.append q).collapse run = (t.collapse run >>= fun _ => q.collapse run) := by
  simp [Asar.collapse, Asar.append]

theorem Asar.append_assoc (t q r : Asar p) :
    ((t.append q).append r).collapse run = (t.append (q.append r)).collapse run := by
  simp [bind_assoc]

theorem Asar.empty_append (t : Asar p) :
    (Asar.empty.append t).collapse run = t.collapse run := by simp

theorem Asar.append_empty (t : Asar p) :
    (t.append Asar.empty).collapse run = t.collapse run := by
  simp only [Asar.collapse_append, Asar.collapse_empty]
  have h : (fun _ : PUnit => (pure PUnit.unit : m PUnit)) = Pure.pure := by
    funext x; cases x; rfl
  rw [h, bind_pure]

/-- A first-order traversal plan. Each step requests one focus from left to right.
The continuation is ordinary applicative reconstruction, with no effect-dependent requests. -/
inductive Traversal (a b : Type u) : Type u → Type (u+1) where
  | pure : t → Traversal a b t
  | step : a → Traversal a b (b → t) → Traversal a b t

def Traversal.compile (f : a → Najm p e b) : Traversal a b t → Najm p e t
  | .pure t => Najm.pure t
  | .step x tail => Najm.lift2 (fun y k => k y) (f x) (tail.compile f)

def Traversal.eval (f : a → m b) : Traversal a b t → m t
  | .pure t => Pure.pure t
  | .step x tail => f x >>= fun y => tail.eval f >>= fun k => Pure.pure (k y)

theorem Traversal.collapse_compile (f : a → Najm p e b) (t : Traversal a b s) (e₀ : e) :
    (t.compile f).collapse run e₀ = t.eval (fun x => (f x).collapse run e₀) := by
  induction t with
  | pure => simp [Traversal.compile, Traversal.eval]
  | step x tail ih => simp [Traversal.compile, Traversal.eval, ih]

def Najm.wander (plan : s → Traversal a b t) (n : Najm p a b) : Najm p s t :=
  Najm.ask.bind (fun s₀ => (plan s₀).compile (fun x => (Najm.pure x).comp n))

theorem Najm.collapse_wander (plan : s → Traversal a b t) (n : Najm p a b) (s₀ : s) :
    (n.wander plan).collapse run s₀ = (plan s₀).eval (n.collapse run) := by
  simp [Najm.wander, Traversal.collapse_compile]

def Traversal.map (f : s → t) : Traversal a b s → Traversal a b t
  | .pure s₀ => .pure (f s₀)
  | .step x tail => .step x (tail.map (fun k => f ∘ k))

def Traversal.list {a b : Type u} : List a → Traversal a b (List b)
  | [] => .pure []
  | x :: xs => .step x ((list xs).map (fun ys y => y :: ys))

def Najm.traverseList (n : Najm p a b) : Najm p (List a) (List b) :=
  n.wander Traversal.list

theorem Traversal.eval_map (t : Traversal a b s) (f : s → t₁) (k : a → m b) :
    (t.map f).eval k = (t.eval k >>= fun y => Pure.pure (f y)) := by
  induction t generalizing t₁ with
  | pure => simp [Traversal.map, Traversal.eval]
  | step x tail ih => simp [Traversal.map, Traversal.eval, ih]

theorem Najm.collapse_traverseList (n : Najm p a b) (xs : List a) :
    n.traverseList.collapse run xs = xs.mapM (n.collapse run) := by
  simp only [Najm.traverseList, Najm.collapse_wander]
  induction xs with
  | nil => simp [Traversal.list, Traversal.eval]
  | cons x xs ih =>
    simp [Traversal.list, Traversal.eval, Traversal.eval_map, List.mapM_cons, ih]

end RemainingCombinators
end NajmVerification


namespace NajmVerification
section RankTwoTraversal

variable {p : Signature.{u,v}}

/-- The optimized operations supplied to the rank-2 traversal. This is local to
the model: the laws are stated after collapse, not as equalities of syntax. -/
local instance syntaxApplicative : Applicative (Najm p e) where
  pure := Najm.pure
  map := Najm.map
  seq f x := f.ap (x ())
  seqLeft x y := x.seqLeft (y ())
  seqRight x y := x.seqRight (y ())

def Najm.wanderRankTwo
    (walk : Semantics.Traversal.{u,max (u+1) v} a b s t)
    (n : Najm p a b) : Najm p s t :=
  Najm.ask.bind (fun s₀ => walk (Najm p s) (fun a₀ => (Najm.pure a₀).comp n) s₀)

/-- For actual rank-2 functions Lean needs the usual applicative naturality
premise explicitly. The first-order plan above also gives an unconditional
collapse theorem at arbitrary target universes. -/
def TraversalNatural {a b s t : Type u} (walk : Semantics.Traversal.{u,w} a b s t) : Prop :=
  ∀ (F G : Type u → Type w) [Applicative F] [Applicative G]
    (η : ∀ {x : Type u}, F x → G x),
    (∀ (x : Type u) (v₀ : x), η (pure v₀) = pure v₀) →
    (∀ (x y : Type u) (f : F (x → y)) (arg : F x),
      η (f <*> arg) = (η f <*> η arg)) →
    ∀ (k : a → F b) (s₀ : s), η (walk F k s₀) = walk G (fun x => η (k x)) s₀

theorem Najm.collapse_wanderRankTwo
    {m : Type u → Type (max (u+1) v)} [Monad m] [LawfulMonad m]
    (run : Interpreter p m) (walk : Semantics.Traversal.{u,max (u+1) v} a b s t)
    (natural : TraversalNatural walk) (n : Najm p a b) (s₀ : s) :
    (n.wanderRankTwo walk).collapse run s₀ = Semantics.wander walk (n.collapse run) s₀ := by
  rw [Najm.wanderRankTwo, Najm.collapse_bind]
  simp only [Najm.collapse_ask, pure_bind, Semantics.wander]
  have h := natural (Najm p s) m (fun x => x.collapse run s₀)
    (fun _ x => Najm.collapse_pure run x s₀)
    (fun _ _ f x => by
      change (f.ap x).collapse run s₀ = f.collapse run s₀ <*> x.collapse run s₀
      simp [Najm.ap, seq_eq_bind_map, ← bind_pure_comp])
    (fun a₀ => (Najm.pure a₀).comp n) s₀
  simpa using h

end RankTwoTraversal

section ObservationalLaws
variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m] [LawfulMonad m]
variable (run : Interpreter p m)

def Najm.Equivalent (n q : Najm p e a) : Prop := n.collapse run = q.collapse run

theorem Najm.category_assoc (n : Najm p a b) (q : Najm p b c) (r : Najm p c d) :
    Najm.Equivalent run ((n.comp q).comp r) (n.comp (q.comp r)) := by
  funext x
  simp [bind_assoc]

theorem Najm.monad_assoc (n : Najm p e a) (k : a → Najm p e b) (l : b → Najm p e c) :
    Najm.Equivalent run ((n.bind k).bind l) (n.bind (fun a₀ => (k a₀).bind l)) := by
  funext x
  simp [bind_assoc]

theorem Najm.first_comp (n : Najm p a b) (q : Najm p b c) :
    Najm.Equivalent run ((n.comp q).first (d := d)) (n.first.comp q.first) := by
  funext x
  simp

theorem Najm.left_comp (n : Najm p a b) (q : Najm p b c) :
    Najm.Equivalent run ((n.comp q).left (c := d)) (n.left.comp q.left) := by
  funext x
  cases x <;> simp [Najm.collapse_left]

/-- A small input can select code in a larger universe. The Haskell pair
(program, argument) is represented here by its two projections. -/
def Najm.apply (code : s → Najm p e a) (argument : s → e) : Najm p s a :=
  Najm.ask.bind (fun s₀ => (Najm.pure (argument s₀)).comp (code s₀))

@[simp] theorem Najm.collapse_apply (code : s → Najm p e a) (argument : s → e) (s₀ : s) :
    (Najm.apply code argument).collapse run s₀ = (code s₀).collapse run (argument s₀) := by
  simp [Najm.apply]

theorem Najm.apply_beta (n : Najm p e a) :
    Najm.Equivalent run (Najm.apply (fun _ : e => n) id) n := by
  funext x; simp

/-- Category identity fast paths are observationally sound. The normalized
Await representation deliberately does not test function equality. -/
theorem Najm.category_id_right (n : Najm p e a) :
    Najm.Equivalent run (n.comp Najm.ask) n := by
  funext input
  simp

theorem Najm.category_id_left (n : Najm p e a) :
    Najm.Equivalent run (Najm.ask.comp n) n := by
  funext input
  simp

end ObservationalLaws
end NajmVerification

namespace NajmVerification
section OptimizedInterpreter

variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m]

mutual
  def Tara.run (run : Interpreter p m) (t : Tara p e a) (input : e) : m a :=
    match t with
    | .tid => pure input
    | .leaf op => run _ _ op input
    | .seq t q => t.discard run input *> q.run run input
    | .dlg .tid h .tid => pure (h.run input)
    | .dlg .tid h q => q.run run (h.run input)
    | .dlg t (.done h) .tid => (fun _ => h) <$> t.discard run input
    | .dlg t (.await h) .tid => h <$> t.run run input
    | .dlg t (.done h) q => t.discard run input *> q.run run h
    | .dlg t (.await h) q => t.run run input >>= fun x => q.run run (h x)
    | .genDone .tid (.mk .tid h) => pure (h.run input)
    | .genDone .tid (.mk q (.done a)) => (fun _ => a) <$> q.discard run input
    | .genDone .tid (.mk q (.await h)) => h <$> q.run run input
    | .genDone t (.mk .tid h) => (fun _ => h.run input) <$> t.discard run input
    | .genDone t (.mk q (.done a)) =>
        (fun _ => a) <$> (t.discard run input *> q.discard run input)
    | .genDone t (.mk q (.await h)) =>
        h <$> (t.discard run input *> q.run run input)
    | .genAwait .tid k => (k input).run run input
    | .genAwait t k => t.run run input >>= fun x => (k x).run run input
    | .sel choose l r => match choose input with
      | .inl i => l.run run i
      | .inr i => r.run run i
    | .qes t q => t.run run input <* q.discard run input
    | .zip t q => t.run run input >>= fun x => q.run run input >>= fun y => pure (x, y)
    | .fst l r t q => t.run run (l input) <* q.discard run (r input)
    | .snd l r t q => t.discard run (l input) *> q.run run (r input)
    | .prd l r t q => t.run run (l input) >>= fun x => q.run run (r input) >>= fun y => pure (x, y)
  termination_by structural t

  def Tara.discard (run : Interpreter p m) (t : Tara p e a) (input : e) : m PUnit.{u+1} :=
    match t with
    | .tid => pure PUnit.unit
    | .leaf op => (fun _ => PUnit.unit) <$> run _ _ op input
    | .seq t q => t.discard run input *> q.discard run input
    | .dlg .tid _ .tid => pure PUnit.unit
    | .dlg .tid h q => q.discard run (h.run input)
    | .dlg t _ .tid => t.discard run input
    | .dlg t (.done h) q => t.discard run input *> q.discard run h
    | .dlg t (.await h) q => t.run run input >>= fun x => q.discard run (h x)
    | .genDone .tid (.mk .tid _) => pure PUnit.unit
    | .genDone .tid (.mk q _) => q.discard run input
    | .genDone t (.mk .tid _) => t.discard run input
    | .genDone t (.mk q _) => t.discard run input *> q.discard run input
    | .genAwait .tid k => (k input).discard run input
    | .genAwait t k => t.run run input >>= fun x => (k x).discard run input
    | .sel choose l r => match choose input with
      | .inl i => l.discard run i
      | .inr i => r.discard run i
    | .qes t q => t.discard run input *> q.discard run input
    | .zip t q => t.discard run input *> q.discard run input
    | .fst l r t q => t.discard run (l input) *> q.discard run (r input)
    | .snd l r t q => t.discard run (l input) *> q.discard run (r input)
    | .prd l r t q => t.discard run (l input) *> q.discard run (r input)
  termination_by structural t

  def Najm.run (run : Interpreter p m) (n : Najm p e a) (input : e) : m a :=
    match n with
    | .mk t (.done a) => (fun _ => a) <$> t.discard run input
    | .mk t (.await h) => h <$> t.run run input
  termination_by structural n

  def Najm.discard (run : Interpreter p m) (n : Najm p e a) (input : e) : m PUnit.{u+1} :=
    match n with
    | .mk t _ => t.discard run input
  termination_by structural n
end

variable [LawfulMonad m]

@[simp] theorem Najm.run_thru (run : Interpreter p m) (t : Tara p e a) (input : e) :
    (Najm.mk t .thru).run run input = t.run run input := by
  simp [Najm.run, Await.thru]

set_option maxHeartbeats 1000000 in
mutual
  theorem Tara.run_eq_collapse (run : Interpreter p m) (t : Tara p e a) (input : e) :
      t.run run input = t.collapse run input :=
    match t with
    | .tid => rfl
    | .leaf _ => rfl
    | .seq t q => by
      simp [Tara.run, t.discard_eq_collapse run input, q.run_eq_collapse run input,
        seqRight_eq_bind]
    | .sel choose l r => by
      cases h : choose input with
      | inl a => simpa [Tara.run, h] using l.run_eq_collapse run a
      | inr a => simpa [Tara.run, h] using r.run_eq_collapse run a
    | .dlg t h q => by
      have ht := t.run_eq_collapse run input
      have hd := t.discard_eq_collapse run input
      have hq := q.run_eq_collapse run
      cases t <;> cases h <;> cases q <;>
        simp [Tara.run, ↓ht, ↓hd, ↓hq, seqRight_eq_bind, bind_assoc] at *
    | .genDone t (.mk q h) => by
      have ht := t.discard_eq_collapse run input
      have hq := q.run_eq_collapse run input
      have hd := q.discard_eq_collapse run input
      cases t <;> cases q <;> cases h <;>
        simp [Tara.run, ↓ht, ↓hq, ↓hd, seqRight_eq_bind, bind_assoc] at *
    | .genAwait t k => by
      have ht := t.run_eq_collapse run input
      have hk x := (k x).run_eq_collapse run input
      cases t <;> simp [Tara.run, ↓ht, ↓hk] at *
    | .qes t q => by
      simp [Tara.run, t.run_eq_collapse run input, q.discard_eq_collapse run input, seqLeft_eq_bind]
    | .zip t q => by
      simp [Tara.run, t.run_eq_collapse run input, q.run_eq_collapse run input]
    | .fst l r t q => by
      simp [Tara.run, t.run_eq_collapse run (l input), q.discard_eq_collapse run (r input), seqLeft_eq_bind]
    | .snd l r t q => by
      simp [Tara.run, t.discard_eq_collapse run (l input), q.run_eq_collapse run (r input), seqRight_eq_bind]
    | .prd l r t q => by
      simp [Tara.run, t.run_eq_collapse run (l input), q.run_eq_collapse run (r input)]
  termination_by structural t

  theorem Tara.discard_eq_collapse (run : Interpreter p m) (t : Tara p e a) (input : e) :
      t.discard run input = (fun _ => PUnit.unit) <$> t.collapse run input :=
    match t with
    | .tid => by simp [Tara.discard]
    | .leaf _ => rfl
    | .seq t q => by
      simp [Tara.discard, t.discard_eq_collapse run input, q.discard_eq_collapse run input,
        seqRight_eq_bind]
    | .sel choose l r => by
      cases h : choose input with
      | inl a => simpa [Tara.discard, h, bind_assoc] using l.discard_eq_collapse run a
      | inr a => simpa [Tara.discard, h, bind_assoc] using r.discard_eq_collapse run a
    | .dlg t h q => by
      have ht := t.run_eq_collapse run input
      have hd := t.discard_eq_collapse run input
      have hq := q.discard_eq_collapse run
      cases t <;> cases h <;> cases q <;>
        simp [Tara.discard, ↓ht, ↓hd, ↓hq, seqRight_eq_bind, bind_assoc] at *
    | .genDone t (.mk q h) => by
      have ht := t.discard_eq_collapse run input
      have hq := q.discard_eq_collapse run input
      cases t <;> cases q <;> cases h <;>
        simp [Tara.discard, ↓ht, ↓hq, seqRight_eq_bind, bind_assoc] at *
    | .genAwait t k => by
      have ht := t.run_eq_collapse run input
      have hk x := (k x).discard_eq_collapse run input
      cases t <;> simp [Tara.discard, ↓ht, ↓hk] at *
    | .qes t q => by
      simp [Tara.discard, t.discard_eq_collapse run input, q.discard_eq_collapse run input,
        seqRight_eq_bind]
    | .zip t q => by
      simp [Tara.discard, t.discard_eq_collapse run input, q.discard_eq_collapse run input,
        seqRight_eq_bind]
    | .fst l r t q => by
      simp [Tara.discard, t.discard_eq_collapse run (l input), q.discard_eq_collapse run (r input),
        seqRight_eq_bind]
    | .snd l r t q => by
      simp [Tara.discard, t.discard_eq_collapse run (l input), q.discard_eq_collapse run (r input),
        seqRight_eq_bind]
    | .prd l r t q => by
      simp [Tara.discard, t.discard_eq_collapse run (l input), q.discard_eq_collapse run (r input),
        seqRight_eq_bind]
  termination_by structural t

  theorem Najm.run_eq_collapse (run : Interpreter p m) (n : Najm p e a) (input : e) :
      n.run run input = n.collapse run input :=
    match n with
    | .mk t (.done a) => by
      simp [Najm.run, t.discard_eq_collapse run input]
    | .mk t (.await h) => by
      simp [Najm.run, t.run_eq_collapse run input]
  termination_by structural n

  theorem Najm.discard_eq_collapse (run : Interpreter p m) (n : Najm p e a) (input : e) :
      n.discard run input = (fun _ => PUnit.unit) <$> n.collapse run input :=
    match n with
    | .mk t h => by simp [Najm.discard, t.discard_eq_collapse run input]
  termination_by structural n
end

end OptimizedInterpreter
end NajmVerification


namespace NajmVerification
section Interpretation
variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m] [LawfulMonad m]
variable (run : Interpreter p m)

def Kesan.interpret (handle : Interpreter p m) (t : Kesan p e) (input : e) : m PUnit :=
  match t with
  | .mk body => body.discard handle input

theorem Kesan.run_eq_collapse (t : Kesan p e) (input : e) :
    t.interpret run input = t.collapse run input := by
  cases t with
  | mk body => simp [Kesan.interpret, Kesan.collapse, Kesan.toNajm, Tara.discard_eq_collapse]

def Asar.interpret (handle : Interpreter p m) (t : Asar p) : m PUnit :=
  t.toKesan.interpret handle PUnit.unit

theorem Asar.run_eq_collapse (t : Asar p) : t.interpret run = t.collapse run := by
  exact Kesan.run_eq_collapse run t.toKesan PUnit.unit

theorem Najm.apply_input (code : s → Najm p e a) (f : d → e) (arg : s → d) :
    Najm.Equivalent run (Najm.apply (fun x => (code x).local f) arg)
      (Najm.apply code (f ∘ arg)) := by
  funext x
  simp [Function.comp_def]

theorem Najm.apply_output (code : s → Najm p e a) (arg : s → e) (next : Najm p a b) :
    Najm.Equivalent run (Najm.apply (fun x => (code x).comp next) arg)
      ((Najm.apply code arg).comp next) := by
  funext x
  simp

end Interpretation

section Quotient
variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m]
variable (run : Interpreter p m) (e a : Type u)

/-- Programs are identified when the chosen interpretation cannot distinguish them. -/
def Najm.observation : Setoid (Najm p e a) where
  r := Najm.Equivalent run
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def Najm.Realizable := {f : e → m a // ∃ n : Najm p e a, n.collapse run = f}

def Najm.collapseQuotient :
    Quotient (Najm.observation run e a) → Najm.Realizable run e a :=
  Quotient.lift (fun n => ⟨n.collapse run, ⟨n, rfl⟩⟩)
    (fun _ _ h => Subtype.ext h)

theorem Najm.collapseQuotient_injective : Function.Injective (Najm.collapseQuotient run e a) := by
  intro x y h
  revert h
  refine Quotient.inductionOn x (fun n => ?_)
  refine Quotient.inductionOn y (fun q h => ?_)
  exact Quotient.sound (congrArg Subtype.val h)

theorem Najm.collapseQuotient_surjective : Function.Surjective (Najm.collapseQuotient run e a) := by
  rintro ⟨f, n, h⟩
  exact ⟨Quotient.mk _ n, Subtype.ext h⟩

end Quotient
end NajmVerification

namespace NajmVerification
section Substitution

universe v₂

variable {p : Signature.{u,v}} {q : Signature.{u,v₂}}
variable {m : Type u → Type w} [Monad m]

abbrev TaraReplacement (p : Signature.{u,v}) (q : Signature.{u,v₂}) :=
  {a b : Type u} → p a b → Tara q a b

abbrev NajmReplacement (p : Signature.{u,v}) (q : Signature.{u,v₂}) :=
  {a b : Type u} → p a b → Najm q a b

abbrev PrimitiveMap (p : Signature.{u,v}) (q : Signature.{u,v₂}) :=
  {a b : Type u} → p a b → q a b

mutual
  def Tara.mapT (f : TaraReplacement p q) (t : Tara p e a) : Tara q e a :=
    match t with
    | .tid => .tid
    | .leaf op => f op
    | .seq t q => .seq (t.mapT f) (q.mapT f)
    | .sel choose l r => .sel choose (l.mapN f) (r.mapN f)
    | .dlg t h q => .dlg (t.mapT f) h (q.mapT f)
    | .genDone t n => .genDone (t.mapT f) (n.mapN f)
    | .genAwait t k => .genAwait (t.mapT f) (fun x => (k x).mapN f)
    | .qes t q => .qes (t.mapT f) (q.mapT f)
    | .zip t q => .zip (t.mapT f) (q.mapT f)
    | .fst l r t q => .fst l r (t.mapT f) (q.mapT f)
    | .snd l r t q => .snd l r (t.mapT f) (q.mapT f)
    | .prd l r t q => .prd l r (t.mapT f) (q.mapT f)
  termination_by structural t

  def Najm.mapN (f : TaraReplacement p q) (n : Najm p e a) : Najm q e a :=
    match n with
    | .mk t h => .mk (t.mapT f) h
  termination_by structural n
end

def Najm.hoistN (f : PrimitiveMap p q) (n : Najm p e a) : Najm q e a :=
  n.mapN (fun op => .leaf (f op))

def Kesan.hoist (f : PrimitiveMap p q) : Kesan p e → Kesan q e
  | .mk t => .mk (t.mapT (fun op => .leaf (f op)))

def Najm.substN (f : NajmReplacement p q) (n : Najm p e a) : Najm q e a :=
  n.mapN (fun op => Tara.bind .tid (.done (f op)))

mutual
  theorem Tara.collapse_mapT (run : Interpreter q m) (f : TaraReplacement p q)
      (t : Tara p e a) (input : e) :
      (t.mapT f).collapse run input =
        t.collapse (fun _ _ op arg => (f op).collapse run arg) input :=
    match t with
    | .tid => rfl
    | .leaf _ => rfl
    | .seq t q => by
      simp [Tara.mapT, t.collapse_mapT run f input, q.collapse_mapT run f input]
    | .sel choose l r => by
      cases h : choose input with
      | inl a => simpa [Tara.mapT, h] using l.collapse_mapN run f a
      | inr a => simpa [Tara.mapT, h] using r.collapse_mapN run f a
    | .dlg t h q => by
      simp [Tara.mapT, t.collapse_mapT run f input, q.collapse_mapT run f]
    | .genDone t n => by
      simp [Tara.mapT, t.collapse_mapT run f input, n.collapse_mapN run f input]
    | .genAwait t k => by
      have hk x := (k x).collapse_mapN run f input
      simp [Tara.mapT, t.collapse_mapT run f input, hk]
    | .qes t q => by
      simp [Tara.mapT, t.collapse_mapT run f input, q.collapse_mapT run f input]
    | .zip t q => by
      simp [Tara.mapT, t.collapse_mapT run f input, q.collapse_mapT run f input]
    | .fst l r t q => by
      simp [Tara.mapT, t.collapse_mapT run f (l input), q.collapse_mapT run f (r input)]
    | .snd l r t q => by
      simp [Tara.mapT, t.collapse_mapT run f (l input), q.collapse_mapT run f (r input)]
    | .prd l r t q => by
      simp [Tara.mapT, t.collapse_mapT run f (l input), q.collapse_mapT run f (r input)]
  termination_by structural t

  theorem Najm.collapse_mapN (run : Interpreter q m) (f : TaraReplacement p q)
      (n : Najm p e a) (input : e) :
      (n.mapN f).collapse run input =
        n.collapse (fun _ _ op arg => (f op).collapse run arg) input :=
    match n with
    | .mk t _ => by simp [Najm.mapN, t.collapse_mapT run f input]
  termination_by structural n
end

@[simp] theorem Najm.collapse_hoistN (run : Interpreter q m) (f : PrimitiveMap p q)
    (n : Najm p e a) (input : e) :
    (n.hoistN f).collapse run input =
      n.collapse (fun x y op arg => run x y (f op) arg) input := by
  simp [Najm.hoistN, Najm.collapse_mapN]

variable [LawfulMonad m]

@[simp] theorem Kesan.collapse_hoist (run : Interpreter q m) (f : PrimitiveMap p q)
    (t : Kesan p e) (input : e) :
    (t.hoist f).collapse run input =
      t.collapse (fun x y op arg => run x y (f op) arg) input := by
  cases t
  simp [Kesan.collapse, Kesan.hoist, Kesan.toNajm, Tara.collapse_mapT]

@[simp] theorem Najm.collapse_substN (run : Interpreter q m) (f : NajmReplacement p q)
    (n : Najm p e a) (input : e) :
    (n.substN f).collapse run input =
      n.collapse (fun _ _ op arg => (f op).collapse run arg) input := by
  simp [Najm.substN, Najm.collapse_mapN]

@[simp] theorem Najm.collapse_ins (run : Interpreter p m) (op : p e a) (input : e) :
    (Najm.ins op).collapse run input = run e a op input := by
  simp [Najm.ins]

@[simp] theorem Najm.collapse_mapIns (run : Interpreter p m) (f : a → b)
    (op : p e a) (input : e) :
    (Najm.mapIns f op).collapse run input = f <$> run e a op input := by
  simp [Najm.mapIns]

@[simp] theorem Najm.collapse_insConst (run : Interpreter p m) (v : b)
    (op : p e a) (input : e) :
    (Najm.insConst v op).collapse run input = (fun _ => v) <$> run e a op input := by
  simp [Najm.insConst]

theorem Najm.substN_identity (run : Interpreter p m) (n : Najm p e a) :
    (n.substN (fun op => Najm.ins op)).collapse run = n.collapse run := by
  funext input
  simp

theorem Najm.substN_ins (run : Interpreter q m) (f : NajmReplacement p q)
    (op : p e a) :
    ((Najm.ins op).substN f).collapse run = (f op).collapse run := by
  funext input
  simp

theorem Najm.substN_comp {r : Signature.{u,w'}} (run : Interpreter r m)
    (f : NajmReplacement p q) (g : NajmReplacement q r) (n : Najm p e a) :
    ((n.substN f).substN g).collapse run =
      (n.substN (fun op => (f op).substN g)).collapse run := by
  funext input
  simp only [Najm.collapse_substN]

theorem Najm.hoistN_eq_substN (run : Interpreter q m) (f : PrimitiveMap p q)
    (n : Najm p e a) :
    (n.hoistN f).collapse run = (n.substN (fun op => Najm.ins (f op))).collapse run := by
  funext input
  simp

end Substitution
end NajmVerification


namespace NajmVerification
section OtherInterpreters

/-! The ArrowApply/ArrowChoice and MonadReader/Choice folds, specialized
to Kleisli arrows and the concrete reader interpretation respectively.
In either specialization, composition and local bind have these same
pointwise monadic equations. This verifies the common Kleisli/reader
semantics, not the laws of arbitrary target arrows or profunctors. -/

variable {p : Signature.{u,v}} {m : Type u → Type w} [Monad m]

mutual
  def Tara.runPF (handle : Interpreter p m) (t : Tara p e a) (input : e) : m a :=
    match t with
    | .tid => pure input
    | .leaf op => handle _ _ op input
    | .seq t q => t.discardPF handle input *> q.runPF handle input
    | .qes t q => t.runPF handle input <* q.discardPF handle input
    | .zip t q => Prod.mk <$> t.runPF handle input <*> q.runPF handle input
    | .fst l r t q => t.runPF handle (l input) <* q.discardPF handle (r input)
    | .snd l r t q => t.discardPF handle (l input) *> q.runPF handle (r input)
    | .prd l r t q => Prod.mk <$> t.runPF handle (l input) <*> q.runPF handle (r input)
    | .sel choose l r => match choose input with
      | .inl i => l.runPF handle i
      | .inr i => r.runPF handle i
    | .dlg t (.done a) q => t.discardPF handle input *> q.runPF handle a
    | .dlg t h q => t.runPF handle input >>= fun a => q.runPF handle (h.run a)
    | .genDone t n => t.discardPF handle input *> n.runPF handle input
    | .genAwait t k => t.runPF handle input >>= fun a => (k a).runPF handle input
  termination_by structural t

  def Tara.discardPF (handle : Interpreter p m) (t : Tara p e a) (input : e) : m PUnit.{u+1} :=
    match t with
    | .tid => pure PUnit.unit
    | .leaf op => (fun _ => PUnit.unit) <$> handle _ _ op input
    | .seq t q => t.discardPF handle input *> q.discardPF handle input
    | .qes t q => t.discardPF handle input *> q.discardPF handle input
    | .zip t q => t.discardPF handle input *> q.discardPF handle input
    | .fst l r t q => t.discardPF handle (l input) *> q.discardPF handle (r input)
    | .snd l r t q => t.discardPF handle (l input) *> q.discardPF handle (r input)
    | .prd l r t q => t.discardPF handle (l input) *> q.discardPF handle (r input)
    | .sel choose l r => match choose input with
      | .inl i => l.discardPF handle i
      | .inr i => r.discardPF handle i
    | .dlg t _ .tid => t.discardPF handle input
    | .dlg t (.done a) q => t.discardPF handle input *> q.discardPF handle a
    | .dlg t h q => t.runPF handle input >>= fun a => q.discardPF handle (h.run a)
    | .genDone t n => t.discardPF handle input *> n.discardPF handle input
    | .genAwait t k => t.runPF handle input >>= fun a => (k a).discardPF handle input
  termination_by structural t

  def Najm.runPF (handle : Interpreter p m) (n : Najm p e a) (input : e) : m a :=
    match n with
    | .mk t (.done a) => (fun _ => a) <$> t.discardPF handle input
    | .mk t (.await h) => h <$> t.runPF handle input
  termination_by structural n

  def Najm.discardPF (handle : Interpreter p m) (n : Najm p e a) (input : e) : m PUnit.{u+1} :=
    match n with
    | .mk t _ => t.discardPF handle input
  termination_by structural n
end

/-- Pointwise form of the reader/profunctor selectF helper. -/
def selectFModel (l : b → m a) (r : c → m a) (input : Sum b c) : m a :=
  (match input with
    | .inl b => Sum.inl <$> l b
    | .inr c => pure (.inr c)) >>= fun selected =>
      match selected with
      | .inl a => pure a
      | .inr c => r c
variable [LawfulMonad m]

@[simp] theorem selectFModel_eq_fanin (l : b → m a) (r : c → m a) (input : Sum b c) :
    selectFModel l r input = (match input with
      | .inl b => l b
      | .inr c => r c) := by
  cases input <;> simp [selectFModel]
mutual
  theorem Tara.runPF_eq_collapse (handle : Interpreter p m) (t : Tara p e a) (input : e) :
      t.runPF handle input = t.collapse handle input :=
    match t with
    | .tid => rfl
    | .leaf _ => rfl
    | .seq t q => by
      simp [Tara.runPF, t.discardPF_eq_collapse handle input, q.runPF_eq_collapse handle input,
        seqRight_eq_bind]
    | .qes t q => by
      simp [Tara.runPF, t.runPF_eq_collapse handle input, q.discardPF_eq_collapse handle input,
        seqLeft_eq_bind]
    | .zip t q => by
      simp [Tara.runPF, t.runPF_eq_collapse handle input, q.runPF_eq_collapse handle input,
        seq_eq_bind_map]
    | .fst l r t q => by
      simp [Tara.runPF, t.runPF_eq_collapse handle (l input), q.discardPF_eq_collapse handle (r input), seqLeft_eq_bind]
    | .snd l r t q => by
      simp [Tara.runPF, t.discardPF_eq_collapse handle (l input), q.runPF_eq_collapse handle (r input), seqRight_eq_bind]
    | .prd l r t q => by
      simp [Tara.runPF, t.runPF_eq_collapse handle (l input), q.runPF_eq_collapse handle (r input), seq_eq_bind_map]
    | .sel choose l r => by
      cases h : choose input with
      | inl i => simpa [Tara.runPF, h] using l.runPF_eq_collapse handle i
      | inr i => simpa [Tara.runPF, h] using r.runPF_eq_collapse handle i
    | .dlg t h q => by
      have ht := t.runPF_eq_collapse handle input
      have hd := t.discardPF_eq_collapse handle input
      have hq := q.runPF_eq_collapse handle
      cases h <;> simp [Tara.runPF, ht, hd, hq, seqRight_eq_bind]
    | .genDone t n => by
      simp [Tara.runPF, t.discardPF_eq_collapse handle input, n.runPF_eq_collapse handle input, seqRight_eq_bind]
    | .genAwait t k => by
      have hk a := (k a).runPF_eq_collapse handle input
      simp [Tara.runPF, t.runPF_eq_collapse handle input, hk]
  termination_by structural t

  theorem Tara.discardPF_eq_collapse (handle : Interpreter p m) (t : Tara p e a) (input : e) :
      t.discardPF handle input = (fun _ => PUnit.unit) <$> t.collapse handle input :=
    match t with
    | .tid => by simp [Tara.discardPF]
    | .leaf _ => rfl
    | .seq t q => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle input, q.discardPF_eq_collapse handle input, seqRight_eq_bind]
    | .qes t q => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle input, q.discardPF_eq_collapse handle input, seqRight_eq_bind]
    | .zip t q => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle input, q.discardPF_eq_collapse handle input, seqRight_eq_bind]
    | .fst l r t q => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle (l input), q.discardPF_eq_collapse handle (r input), seqRight_eq_bind]
    | .snd l r t q => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle (l input), q.discardPF_eq_collapse handle (r input), seqRight_eq_bind]
    | .prd l r t q => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle (l input), q.discardPF_eq_collapse handle (r input), seqRight_eq_bind]
    | .sel choose l r => by
      cases h : choose input with
      | inl i => simpa [Tara.discardPF, h, bind_assoc] using l.discardPF_eq_collapse handle i
      | inr i => simpa [Tara.discardPF, h, bind_assoc] using r.discardPF_eq_collapse handle i
    | .dlg t h q => by
      have ht := t.runPF_eq_collapse handle input
      have hd := t.discardPF_eq_collapse handle input
      have hq := q.discardPF_eq_collapse handle
      cases h <;> cases q <;> simp [Tara.discardPF, ↓ht, ↓hd, ↓hq, seqRight_eq_bind] at *
    | .genDone t n => by
      simp [Tara.discardPF, t.discardPF_eq_collapse handle input, n.discardPF_eq_collapse handle input, seqRight_eq_bind]
    | .genAwait t k => by
      have hk a := (k a).discardPF_eq_collapse handle input
      simp [Tara.discardPF, t.runPF_eq_collapse handle input, hk]
  termination_by structural t

  theorem Najm.runPF_eq_collapse (handle : Interpreter p m) (n : Najm p e a) (input : e) :
      n.runPF handle input = n.collapse handle input :=
    match n with
    | .mk t h => by
      have ht := t.runPF_eq_collapse handle input
      have hd := t.discardPF_eq_collapse handle input
      cases h <;> simp [Najm.runPF, ht, hd]
  termination_by structural n

  theorem Najm.discardPF_eq_collapse (handle : Interpreter p m) (n : Najm p e a) (input : e) :
      n.discardPF handle input = (fun _ => PUnit.unit) <$> n.collapse handle input :=
    match n with
    | .mk t _ => by simp [Najm.discardPF, t.discardPF_eq_collapse handle input]
  termination_by structural n
end

end OtherInterpreters
end NajmVerification



namespace NajmVerification

universe u v w z

/- Gawai splits its Await argument for structural recursion, as Tara does. -/
mutual
  inductive Gawai (p : Type u → Type v) : Type u → Type (max (u+1) v (z+1)) where
    | empty : Gawai p PUnit
    | ins : p a → Gawai p a
    | najm : {q : Signature.{u,z}} → Interpreter q p → Najm q PUnit a → Gawai p a
    | done : Gawai p x → Kerja p a → Gawai p a
    | await : Gawai p x → (x → Kerja p a) → Gawai p a
    | qes : Gawai p a → Gawai p y → Gawai p a

  inductive Kerja (p : Type u → Type v) : Type u → Type (max (u+1) v (z+1)) where
    | mk : Gawai p x → Await x a → Kerja p a
end

variable {p : Type u → Type v} {m : Type u → Type w}
abbrev KerjaHandler (p : Type u → Type v) (m : Type u → Type w) :=
  (a : Type u) → p a → m a

section Fold
variable [Monad m]

mutual
  def Gawai.collapse (run : KerjaHandler p m) (g : Gawai p a) : m a :=
    match g with
    | .empty => pure PUnit.unit
    | .ins op => run _ op
    | .najm handle n => n.collapse (fun x y op input => run y (handle x y op input)) PUnit.unit
    | .done g k => g.collapse run >>= fun _ => k.collapse run
    | .await g k => g.collapse run >>= fun x => (k x).collapse run
    | .qes g q => g.collapse run >>= fun x => q.collapse run >>= fun _ => pure x
  termination_by structural g

  def Kerja.collapse (run : KerjaHandler p m) (k : Kerja p a) : m a :=
    match k with
    | .mk g h => g.collapse run >>= fun x => pure (h.run x)
  termination_by structural k
end

attribute [simp] Gawai.collapse.eq_1 Gawai.collapse.eq_2 Gawai.collapse.eq_3
  Gawai.collapse.eq_4 Gawai.collapse.eq_5 Gawai.collapse.eq_6 Kerja.collapse.eq_1

mutual
  def Gawai.run (handle : KerjaHandler p m) (g : Gawai p a) : m a :=
    match g with
    | .empty => pure PUnit.unit
    | .ins op => handle _ op
    | .najm run n => n.run (fun x y op input => handle y (run x y op input)) PUnit.unit
    | .done g k => g.discard handle *> k.run handle
    | .await g k => g.run handle >>= fun x => (k x).run handle
    | .qes g q => g.run handle <* q.discard handle
  termination_by structural g

  def Gawai.discard (handle : KerjaHandler p m) (g : Gawai p a) : m PUnit :=
    match g with
    | .empty => pure PUnit.unit
    | .ins op => (fun _ => PUnit.unit) <$> handle _ op
    | .najm run n => n.discard (fun x y op input => handle y (run x y op input)) PUnit.unit
    | .done g k => g.discard handle *> k.discard handle
    | .await g k => g.run handle >>= fun x => (k x).discard handle
    | .qes g q => g.discard handle *> q.discard handle
  termination_by structural g

  def Kerja.run (handle : KerjaHandler p m) (k : Kerja p a) : m a :=
    match k with
    | .mk g (.done a₀) => (fun _ => a₀) <$> g.discard handle
    | .mk g (.await h) => h <$> g.run handle
  termination_by structural k

  def Kerja.discard (handle : KerjaHandler p m) (k : Kerja p a) : m PUnit :=
    match k with
    | .mk g _ => g.discard handle
  termination_by structural k
end

def Kerja.interpret (k : Kerja m a) : m a := k.run (fun _ x => x)

variable [LawfulMonad m]

@[simp] theorem Kerja.run_thru (handle : KerjaHandler p m) (g : Gawai p a) :
    (Kerja.mk g .thru).run handle = g.run handle := by
  simp [Kerja.run, Await.thru]

mutual
  theorem Gawai.run_eq_collapse (handle : KerjaHandler p m) (g : Gawai p a) :
      g.run handle = g.collapse handle :=
    match g with
    | .empty => rfl
    | .ins _ => rfl
    | .najm run n => by simp [Gawai.run, Najm.run_eq_collapse]
    | .done g k => by
      rw [Gawai.run, g.discard_eq_collapse handle, k.run_eq_collapse handle]
      simp [seqRight_eq_bind]
    | .await g k => by
      have hk x := (k x).run_eq_collapse handle
      simp [Gawai.run, g.run_eq_collapse handle, hk]
    | .qes g q => by
      simp [Gawai.run, g.run_eq_collapse handle, q.discard_eq_collapse handle, seqLeft_eq_bind]
  termination_by structural g

  theorem Gawai.discard_eq_collapse (handle : KerjaHandler p m) (g : Gawai p a) :
      g.discard handle = (g.collapse handle >>= fun _ => pure PUnit.unit) :=
    match g with
    | .empty => by simp [Gawai.discard]
    | .ins _ => by simp [Gawai.discard, ← bind_pure_comp]
    | .najm run n => by simp [Gawai.discard, Najm.discard_eq_collapse, ← bind_pure_comp]
    | .done g k => by
      rw [Gawai.discard, g.discard_eq_collapse handle, k.discard_eq_collapse handle]
      simp [seqRight_eq_bind]
    | .await g k => by
      have hk x := (k x).discard_eq_collapse handle
      simp [Gawai.discard, g.run_eq_collapse handle, hk]
    | .qes g q => by
      simp [Gawai.discard, g.discard_eq_collapse handle, q.discard_eq_collapse handle, seqRight_eq_bind]
  termination_by structural g

  theorem Kerja.run_eq_collapse (handle : KerjaHandler p m) (k : Kerja p a) :
      k.run handle = k.collapse handle :=
    match k with
    | .mk g (.done _) => by
      rw [Kerja.run, g.discard_eq_collapse handle]
      simp [← bind_pure_comp, bind_assoc]
    | .mk g (.await _) => by
      rw [Kerja.run, g.run_eq_collapse handle]
      simp [← bind_pure_comp]
  termination_by structural k

  theorem Kerja.discard_eq_collapse (handle : KerjaHandler p m) (k : Kerja p a) :
      k.discard handle = (k.collapse handle >>= fun _ => pure PUnit.unit) :=
    match k with
    | .mk g _ => by
      rw [Kerja.discard, g.discard_eq_collapse handle]
      simp
  termination_by structural k
end
end Fold

def Kerja.pure (a₀ : a) : Kerja p a := .mk .empty (.done a₀)
def Kerja.ins (op : p a) : Kerja p a := .mk (.ins op) .thru
def Kerja.insConst (b₀ : b) (op : p a) : Kerja p b := .mk (.ins op) (.done b₀)
def Kerja.mapIns (f : a → b) (op : p a) : Kerja p b := .mk (.ins op) (.await f)

def Kerja.map (f : a → b) : Kerja p a → Kerja p b
  | .mk g h => .mk g (h.map f)

def Kerja.replace (b₀ : b) : Kerja p a → Kerja p b
  | .mk g _ => .mk g (.done b₀)

def Kerja.bind : Kerja p a → (a → Kerja p b) → Kerja p b
  | .mk .empty h, k => k (h.run PUnit.unit)
  | .mk g (.done a₀), k =>
    match k a₀ with
    | .mk .empty h => .mk g (.done (h.run PUnit.unit))
    | .mk q h => .mk (.done g (.mk q .thru)) h
  | .mk g (.await f), k => .mk (.await g (k ∘ f)) .thru

def Kerja.joinGawai (g : Gawai p x) (q : Gawai p y) : Await2 x y a → Kerja p a
  | .none a₀ => .mk (.done g (.mk q (.done PUnit.unit))) (.done a₀)
  | .thruL => .mk (.qes g q) .thru
  | .thruR => .mk (.done g (.mk q .thru)) .thru
  | .left f => .mk (.qes g q) (.await f)
  | .right f => .mk (.done g (.mk q .thru)) (.await f)
  | .both f => .mk (.await g (fun x₀ => .mk q (.await (Prod.mk x₀)))) (.await (Function.uncurry f))

def Kerja.lift2 (f : a → b → c) : Kerja p a → Kerja p b → Kerja p c
  | .mk .empty h, .mk .empty k => .pure (f (h.run PUnit.unit) (k.run PUnit.unit))
  | .mk .empty h, .mk q k => .mk q (k.map (f (h.run PUnit.unit)))
  | .mk g h, .mk .empty k => .mk g (h.map (fun x => f x (k.run PUnit.unit)))
  | .mk g h, .mk q k => joinGawai g q (Await2.make (.both f) h k)

def Kerja.apply (f : Kerja p (a → b)) (a₀ : Kerja p a) : Kerja p b :=
  lift2 id f a₀

def Kerja.seqRight : Kerja p a → Kerja p b → Kerja p b
  | .mk .empty _, k => k
  | .mk g _, .mk .empty h => .mk g (.done (h.run PUnit.unit))
  | .mk g h, .mk q k => joinGawai g q (Await2.make .thruR h k)

def Kerja.seqLeft : Kerja p a → Kerja p b → Kerja p a
  | k, .mk .empty _ => k
  | .mk .empty h, .mk q _ => .mk q (.done (h.run PUnit.unit))
  | .mk g h, .mk q k => joinGawai g q (Await2.make .thruL h k)

section Laws
variable [Monad m] [LawfulMonad m] (run : KerjaHandler p m)

@[simp] theorem Kerja.collapse_pure (a₀ : a) :
    (Kerja.pure a₀ : Kerja p a).collapse run = Pure.pure a₀ := by simp [Kerja.pure]

@[simp] theorem Kerja.collapse_ins (op : p a) :
    (Kerja.ins op).collapse run = run _ op := by simp [Kerja.ins]

@[simp] theorem Kerja.collapse_map (f : a → b) (k : Kerja p a) :
    (k.map f).collapse run = f <$> k.collapse run := by
  cases k <;> simp [Kerja.map, ← bind_pure_comp, bind_assoc]

theorem Kerja.collapse_joinGawai (g : Gawai p x) (q : Gawai p y) (d : Await2 x y a) :
    (joinGawai g q d).collapse run =
      (g.collapse run >>= fun x₀ => q.collapse run >>= fun y₀ => Pure.pure (d.eval x₀ y₀)) := by
  cases d <;> simp [joinGawai, Await2.eval, Function.uncurry]

@[simp] theorem Kerja.collapse_bind (k : Kerja p a) (f : a → Kerja p b) :
    (k.bind f).collapse run = (k.collapse run >>= fun x => (f x).collapse run) := by
  cases k with
  | mk g h =>
    cases g <;> cases h <;> simp [Kerja.bind, bind_assoc, Function.comp_def] <;>
      split <;> simp_all [bind_assoc]

@[simp] theorem Kerja.collapse_lift2 (f : a → b → c) (x : Kerja p a) (y : Kerja p b) :
    (lift2 f x y).collapse run =
      (x.collapse run >>= fun a₀ => y.collapse run >>= fun b₀ => Pure.pure (f a₀ b₀)) := by
  cases x with
  | mk g h =>
    cases y with
    | mk q k =>
      cases g <;> cases q <;> simp [lift2, collapse_joinGawai, Await2.eval, bind_assoc]

@[simp] theorem Kerja.collapse_seqRight (x : Kerja p a) (y : Kerja p b) :
    (x.seqRight y).collapse run = (x.collapse run >>= fun _ => y.collapse run) := by
  cases x with
  | mk g h =>
    cases y with
    | mk q k =>
      cases g <;> cases q <;> cases k <;>
        simp [seqRight, collapse_joinGawai, Await2.eval, bind_assoc]

@[simp] theorem Kerja.collapse_seqLeft (x : Kerja p a) (y : Kerja p b) :
    (x.seqLeft y).collapse run =
      (x.collapse run >>= fun a₀ => y.collapse run >>= fun _ => Pure.pure a₀) := by
  cases x with
  | mk g h =>
    cases y with
    | mk q k =>
      cases g <;> cases q <;> cases h <;>
        simp [seqLeft, collapse_joinGawai, Await2.eval, bind_assoc]

theorem Kerja.bind_left_id (a₀ : a) (k : a → Kerja p b) :
    ((Kerja.pure a₀).bind k).collapse run = (k a₀).collapse run := by simp

theorem Kerja.bind_right_id (x : Kerja p a) :
    (x.bind Kerja.pure).collapse run = x.collapse run := by simp

theorem Kerja.bind_assoc (x : Kerja p a) (f : a → Kerja p b) (g : b → Kerja p c) :
    ((x.bind f).bind g).collapse run = (x.bind (fun a₀ => (f a₀).bind g)).collapse run := by
  simp [LawfulMonad.bind_assoc]

theorem Kerja.apply_eq_bind (f : Kerja p (a → b)) (x : Kerja p a) :
    (f.apply x).collapse run = (f.bind fun g => x.bind fun a₀ => Kerja.pure (g a₀)).collapse run := by
  simp [Kerja.apply]
end Laws

section Conversion
variable {q : Signature.{u,v}} {m : Type u → Type w}

-- GNajm retains the source program and its handler until interpretation.
def Najm.toKerja (handle : Interpreter q m) (n : Najm q PUnit a) : Kerja.{u,w,v} m a :=
  .mk (.najm handle n) .thru

variable [Monad m] [LawfulMonad m]

theorem Najm.interpret_toKerja (handle : Interpreter q m) (n : Najm q PUnit a) :
    (n.toKerja handle).interpret = n.run handle PUnit.unit := by
  simp [Najm.toKerja, Kerja.interpret, Gawai.run]
end Conversion

end NajmVerification

namespace NajmVerification

universe u v w z

section KerjaHoist
variable {p : Type u → Type v} {q : Type u → Type w} {m : Type u → Type z}

mutual
  def Gawai.hoist (f : KerjaHandler p q) (g : Gawai p a) : Gawai q a :=
    match g with
    | .empty => .empty
    | .ins op => .ins (f _ op)
    | .najm run n => .najm (fun x y op input => f y (run x y op input)) n
    | .done g k => .done (g.hoist f) (k.hoist f)
    | .await g k => .await (g.hoist f) (fun x => (k x).hoist f)
    | .qes g q => .qes (g.hoist f) (q.hoist f)
  termination_by structural g

  def Kerja.hoist (f : KerjaHandler p q) (k : Kerja p a) : Kerja q a :=
    match k with
    | .mk g h => .mk (g.hoist f) h
  termination_by structural k
end

variable [Monad m]

mutual
  theorem Gawai.collapse_hoist (run : KerjaHandler q m) (f : KerjaHandler p q)
      (g : Gawai p a) :
      (g.hoist f).collapse run = g.collapse (fun x op => run x (f x op)) :=
    match g with
    | .empty => by simp [Gawai.hoist]
    | .ins _ => by simp [Gawai.hoist]
    | .najm run n => by simp [Gawai.hoist]
    | .done g k => by simp [Gawai.hoist, g.collapse_hoist run f, k.collapse_hoist run f]
    | .await g k => by
      have hk x := (k x).collapse_hoist run f
      simp [Gawai.hoist, g.collapse_hoist run f, hk]
    | .qes g q => by
      simp [Gawai.hoist, g.collapse_hoist run f, q.collapse_hoist run f]
  termination_by structural g

  theorem Kerja.collapse_hoist (run : KerjaHandler q m) (f : KerjaHandler p q)
      (k : Kerja p a) :
      (k.hoist f).collapse run = k.collapse (fun x op => run x (f x op)) :=
    match k with
    | .mk g _ => by simp [Kerja.hoist, g.collapse_hoist run f]
  termination_by structural k
end

end KerjaHoist
end NajmVerification
