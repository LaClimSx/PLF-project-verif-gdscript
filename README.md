# Formalizing a subset of GodotScript
A project for EPFL Programming Language Foundations course (CS-462).

This project formalizes a subset of GDScript, the scripting language of the Godot game engine, using the Rocq proof assistant, with a focus on its event-driven signal system (awaiting and emitting signals). \
We define a small-step operational semantics for program execution (a program corresponding to a set of classes running together), a type system for this subset, and we prove that the type system is sound.

## Running the code
To run the code, you will need to have Rocq installed. You can find installation instructions on the [Rocq Website](https://rocq-prover.org/install).
We use version 9.1.0 of Rocq for this project.

With Rocq 9.1.0 installed, you can compile the project by running the following command in the project directory:

```bash
make rocq
```

The longer examples of `GDS_Examples_Long.v` take a few minutes to check, so they are compiled separately, after `make rocq`:

```bash
make long
```

### Description of the files:
- `Valuation.v`: Total and partial maps from strings, used for stores and typing contexts.
- `GDS_Inductive.v`: Contains the inductive definitions of the syntax and semantics of the GDScript subset.
- `GDS_Solving.v`: Contains tactics and lemmas to prove examples of GDScript programs.
- `GDS_Examples.v`: Contains examples of GDScript programs and their proofs.
- `GDS_Examples_Long.v`: Contains longer examples of whole programs with 3 or 4 classes, modelled on a small Godot game: an enemy, a player and a HUD; a timer, a coin spawner, a collector and a score label; a door opened by two pressure plates. The end of the file proves that these programs are well typed.
- `GDS_Type_System.v`: Contains the type system: typing of values, operators, expressions, statements (including the runtime statements `frame`, `retFrame` and `endScope`), class declarations and whole programs (`prog_ok`).
- `GDS_Type_Soundness.v`: Contains the proof of type soundness.
- `GDS_Type_Solving.v`: Contains a type inference function for expressions and tactics to prove that a program is well typed (`prog_ok_run`) or ill typed (`inv_typ`).
- `GDS_Type_Examples.v`: Contains examples for the type system: well-typed programs, and ill-typed programs that also get stuck at runtime (see below).

## Demo
The demo for our project consists of our examples of execution, found in `GDS_Examples.v` and `GDS_Examples_Long.v`and `GDS_Type_Examples.v` (described above). They all contain information about the programs and their features. The most representative of actual Godot are the long examples, run with `make long` after `make rocq`.

## Type soundness
The main theorem is `GDS_type_soundness` in `GDS_Type_Soundness.v`:

```coq
Theorem GDS_type_soundness : forall ts n,
  prog_ok ts ->
  exists w readys processes,
    init_all ts w readys processes /\
    forall cfg',
      pmulti processes {| c_world := w; c_code := class_frames 0 readys; c_frames := n |} cfg' ->
      (c_code cfg' = pass /\ c_frames cfg' = 0)
      \/ exists cfg'', pstep processes cfg' cfg''.
```

A well-typed program always completes its initialization, and every configuration reachable from the start of its execution (for any number `n` of process frames) is either finished or can take another step: a well-typed program never gets stuck. The theorem does not claim termination, since `while` loops may run forever.

The proof is complete (no `Admitted`). Its only axiom is functional extensionality (`Print Assumptions GDS_type_soundness`).

### Structure of the proof
`GDS_Type_Soundness.v` is organized in four parts:

1. **Progress.** `Statement_Progress`: a well-typed statement is finished (`pass`), starts with an `await`, or can step. `Process_Progress` lifts this to whole configurations (`pstep`).
2. **Preservation of statements.** `Statement_Preservation`: a step of a well-typed statement gives a well-typed statement, a well-typed local store and a well-typed world. The world invariant `class_store_typ` relates each class state to its typing context, including method bodies, signal bindings and the bodies waiting for a signal. The helper lemmas cover each kind of step (calls, `await`, `bind`, `emit`, end of scope, frames and returns).
3. **Preservation and safety of configurations.** `Process_Preservation` (with the hypothesis that the process bodies are well typed, `bodies_typ`), then `Program_Safety` and `Program_Soundness` for any number of steps.
4. **Initialization.** `init_typ` and `init_all_typ`: a well-typed program initializes into a well-typed world, with well-typed `ready` and `process` bodies. They use `class_store_typ_at`, a variant of the world invariant for a class that is still being built. `initial_config_typ` and the parts above then give `GDS_type_soundness`.

## Examples for the type system
`GDS_Type_Examples.v` first proves `well_typed_not_stuck`, a consequence of `GDS_type_soundness`: a well-typed program never gets stuck (`gets_stuck`), for any number of frames. It then contains:

- **Well-typed programs:** the whole programs of `GDS_Examples.v`, with what type soundness gives for them. The programs of `GDS_Examples_Long.v` are typed at the end of that file.
- **Ill-typed programs:** six programs with typical mistakes. Each one is rejected by the type system, and each one really goes wrong when it runs:

| Mistake | What happens at runtime |
|---|---|
| Adding a `bool` to a `nat` (`bad_add`) | The initialization of the class fails |
| Assigning a `bool` to a `nat` variable (`bad_assign`) | The assignment runs (GDScript is dynamically typed); the program gets stuck when the variable is next used as a `nat` |
| Calling a method with the wrong number of arguments (`bad_arity`) | The call is stuck |
| Binding a method whose parameters do not match the signal's (`bad_bind`) | The binding runs; the emission of the signal is stuck |
| A method with a return value that awaits (`bad_ret`) | The caller is stuck waiting for the value |
| Using a local variable after the end of its block (`bad_scope`) | The assignment is stuck: the variable no longer exists |

The last example shows that ill-typedness also follows from type soundness: `bad_ret` gets stuck, so by `well_typed_not_stuck` it cannot be well typed.
