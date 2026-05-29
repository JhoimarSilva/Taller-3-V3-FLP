#lang eopl

;;Santiago Nuñez - 2225625
;;Jhoimar Silva - 2177167

;;https://github.com/JhoimarSilva/Taller-3-V3-FLP

;;------------------------------------------------------------------------------------

;;Definición BNF para las expresiones del lenguaje
;;  <programa>       ::= <expresion>
;;                      un-programa (exp)
;;  <expresion>    ::= <numero>
;;                     numero-lit (num)
;;                 ::= <identificador>
;;                      var-exp (id)
;;                 ::= (<expresion> <primitiva-binaria> <expresion>)
;;                      primapp-bin-exp (exp1 prim-binaria exp2)
;;                 ::= <primitiva-unaria> (<expresion>)
;;                     primapp-un-exp (prim-unaria exp)
;;                 ::= Si <expresion> entonces <expresion> sino <expresion> finSi
;;                     condicional-exp (test-exp true-exp false-exp)
;;                 ::= declarar (<identificador> = <expresion> (;)){ <expresion> }
;;                     variableLocal-exp(ids exps cuerpo)
;; 
;;  <primitiva-binaria>   ::= | + | ~  | / | * | concat |
;;  <primitiva-unaria>    ::= | longitud | add1 | sub1 |
;;------------------------------------------------------------------------------------

;;------------------------------------------------------------------------------------
;; Especificación léxica
(define lexico
'(
  (espacio (whitespace) skip)
  (comment("%" (arbno (not #\newline))) skip)
  (identificador("@" letter (arbno (or letter digit "?"))) symbol)
  (numero (digit (arbno digit)) number)
  (numero ("-" digit (arbno digit)) number)
  (numero (digit (arbno digit) "." digit (arbno digit)) number)
  (numero ("-" digit (arbno digit) "." digit (arbno digit)) number)
  (texto (letter (arbno (or letter digit "_" "," ":" "-"))) string)
  ))

;;------------------------------------------------------------------------------------
;; Especificación sintáctic
(define gramatica
  '(
    (programa (expresion) un-programa)
    
    (expresion (numero) numero-lit)
    (expresion ("\"" texto "\"") texto-lit)
    (expresion (identificador) var-exp)
    (expresion ("(" expresion primitiva-binaria expresion ")") primapp-bin-exp)
    (expresion (primitiva-unaria "(" expresion ")") primapp-un-exp)
    (expresion ("Si" expresion "{" expresion "}" "sino" "{" expresion "}") condicional-exp)
    (expresion ("declarar" "(" (arbno identificador "=" expresion ";") ")" "{" expresion "}") variableLocal-exp)
    
    ;;Crear Procedimientos
    (expresion ("procedimiento" "(" (separated-list identificador ",") ")" "{" expresion "}") procedimiento-ex)
    
    ;;Evaluar Procedimientos
    (expresion ("evaluar" expresion "(" (separated-list expresion ",") ")" "finEval") app-exp)
    
    ;;Extensión Propuesta para Recursión (letrec infijo)
    ;; Sintaxis: rec (@f1(@x)={cuerpo}; @f2(@y)={cuerpo};) { cuerpo-principal }
    (expresion ("rec" "(" (arbno identificador "(" (separated-list identificador ",") ")" "=" "{" expresion "}" ";") ")" "{" expresion "}") rec-exp)

    (primitiva-binaria ("+") primitiva-suma)
    (primitiva-binaria ("~") primitiva-resta)
    (primitiva-binaria ("*") primitiva-multi)
    (primitiva-binaria ("/") primitiva-div)
    (primitiva-binaria ("concat") primitiva-concat)
    ;; Primitivas booleanas binarias
    (primitiva-binaria (">") primitiva-mayor)
    (primitiva-binaria ("<") primitiva-menor)
    (primitiva-binaria (">=") primitiva-mayor-igual)
    (primitiva-binaria ("<=") primitiva-menor-igual)
    (primitiva-binaria ("!=") primitiva-diferente)
    (primitiva-binaria ("==") primitiva-comparador-igual)
    
    (primitiva-unaria ("longitud") primitiva-longitud)
    (primitiva-unaria ("add1") primitiva-add1)
    (primitiva-unaria ("sub1") primitiva-sub1)
    (primitiva-unaria ("neg") primitiva-negacion-booleana)
    ))

(sllgen:make-define-datatypes lexico gramatica)

(define scan&parse (sllgen:make-string-parser lexico gramatica))
(define interpretador
  (sllgen:make-rep-loop "--> "
    (lambda (pgm) (evaluar-programa pgm))
    (sllgen:make-stream-parser lexico gramatica)))

(define evaluar-programa
  (lambda (pgm)
    (cases programa pgm
      (un-programa (exp) (evaluar-expresion exp (init-env))))))

;;------------------------------------------------------------------------------------
;; Evaluar Expresión
(define evaluar-expresion
  (lambda (exp env)
    (cases expresion exp
      (numero-lit (num) num)
      (texto-lit (txt) txt)
      (var-exp (id) (buscar-variable env id))
      (primapp-bin-exp (exp1 prim-binaria exp2) 
        (aplicar-primitiva-binaria prim-binaria (evaluar-expresion exp1 env) (evaluar-expresion exp2 env)))
      (primapp-un-exp (prim-unaria exp) 
        (aplicar-primitiva-unaria prim-unaria (evaluar-expresion exp env)))
      (condicional-exp (test-exp true-exp false-exp)
        (if (valor-verdad? (evaluar-expresion test-exp env))
            (evaluar-expresion true-exp env)
            (evaluar-expresion false-exp env)))
      (variableLocal-exp (ids exps cuerpo)
        (let ((args (eval-exps exps env)))
          (evaluar-expresion cuerpo (extend-env ids args env))))
      
      ;;Evaluar la creación de procedimientos
      (procedimiento-ex (ids cuerpo) 
        (cerradura ids cuerpo env))
      
      ;;Invocación de procedimientos
      (app-exp (exp exps)
        (let ((proc (evaluar-expresion exp env)) 
              (args (eval-exps exps env)))
          (if (procVal? proc)
              (apply-procedure proc args)
              (eopl:error 'evaluar-expresion "Intento de evaluar un no-procedimiento ~s" proc))))
      
      ;;Implementación de Recursión
      (rec-exp (proc-names idss bodies bodyletrec)
        (evaluar-expresion bodyletrec
                           (extend-env-recursively proc-names idss bodies env)))
    )))

;;------------------------------------------------------------------------------------
;; Ambiente y Búsqueda de Variables

(define-datatype ambiente ambiente?
  (empty-env-record)
  (extended-env-record (syms (list-of symbol?))
                       (vals (list-of scheme-value?))
                       (env ambiente?))
  (recursively-extended-env-record (proc-names (list-of symbol?))
                                   (idss (list-of (list-of symbol?)))
                                   (bodies (list-of expresion?))
                                   (env ambiente?)))

(define scheme-value? (lambda (v) #t))

(define empty-env (lambda () (empty-env-record)))
(define extend-env (lambda (syms vals env) (extended-env-record syms vals env)))

;; Función extend-env-recursively para soportar los llamados recursivos
(define extend-env-recursively
  (lambda (proc-names idss bodies old-env)
    (recursively-extended-env-record proc-names idss bodies old-env)))

(define buscar-variable
  (lambda (env sym)
    (cases ambiente env
      (empty-env-record ()
        (eopl:error 'buscar-variable "Error, la variable ~s no existe" sym))
      (extended-env-record (syms vals env)
                           (let ((pos (list-find-position sym syms)))
                             (if (number? pos)
                                 (list-ref vals pos)
                                 (buscar-variable env sym))))
      (recursively-extended-env-record (proc-names idss bodies old-env)
                                       (let ((pos (list-find-position sym proc-names)))
                                         (if (number? pos)
                                             (cerradura (list-ref idss pos)
                                                        (list-ref bodies pos)
                                                        env)
                                             (buscar-variable old-env sym)))))))

(define init-env
  (lambda ()
    (extend-env '(@a @b @c @d @e) '(1 2 3 "hola" "FLP") (empty-env))))

;;------------------------------------------------------------------------------------
;; Datatype Procedimientos

(define-datatype procVal procVal?
  (cerradura
    (lista-ID (list-of symbol?))
    (exp expresion?)
    (amb ambiente?)))

(define apply-procedure
  (lambda (proc args)
    (cases procVal proc
      (cerradura (ids body env)
                 (evaluar-expresion body (extend-env ids args env))))))

;;------------------------------------------------------------------------------------
;; Booleanos y Primitivas

;; Punto 3
(define valor-verdad?
  (lambda (x)
    (cond
      ((number? x) (not (zero? x)))
      ((boolean? x) x)
      (else #t))))

;; Auxiliar para convertir booleanos
(define bool->num
  (lambda (b)
    (if b 1 0)))

(define aplicar-primitiva-binaria
  (lambda (t-primitiva-binaria exp-1 exp-2)
    (cases primitiva-binaria t-primitiva-binaria
      (primitiva-suma () (+ exp-1 exp-2))
      (primitiva-resta () (- exp-1 exp-2))
      (primitiva-div () (quotient exp-1 exp-2))
      (primitiva-multi () (* exp-1 exp-2))
      (primitiva-concat () (string-append exp-1 exp-2))
      ;; Operaciones lógicas binarias integradas
      (primitiva-mayor () (bool->num (> exp-1 exp-2)))
      (primitiva-menor () (bool->num (< exp-1 exp-2)))
      (primitiva-mayor-igual () (bool->num (>= exp-1 exp-2)))
      (primitiva-menor-igual () (bool->num (<= exp-1 exp-2)))
      (primitiva-diferente () (bool->num (not (equal? exp-1 exp-2))))
      (primitiva-comparador-igual () (bool->num (equal? exp-1 exp-2)))
    )))

(define aplicar-primitiva-unaria
  (lambda (t-primitiva-unaria exp-1)
    (cases primitiva-unaria t-primitiva-unaria
      (primitiva-longitud () (string-length exp-1))
      (primitiva-add1 () (+ exp-1 1))
      (primitiva-sub1 () (- exp-1 1))
      (primitiva-negacion-booleana () (bool->num (not (valor-verdad? exp-1))))
    )))

;;------------------------------------------------------------------------------------
;;Auxiliares de listas
(define list-find-position
  (lambda (sym los)
    (list-index (lambda (sym1) (eqv? sym1 sym)) los)))

(define list-index
  (lambda (pred ls)
    (cond
      ((null? ls) #f)
      ((pred (car ls)) 0)
      (else (let ((list-index-r (list-index pred (cdr ls))))
              (if (number? list-index-r)
                (+ list-index-r 1)
                #f))))))

(define eval-exps (lambda (exps env) (map (lambda (x) (evaluar-expresion x env)) exps)))



;;------------------------------------------------------------------------------------
;Codigos para poner a prueba el lenguaje
;;------------------------------------------------------------------------------------

;;(interpretador)

; a) @sumarDigitos: Suma los dígitos de un entero positivo.
; rec (
;   @sumarDigitos(@n) = {
;     Si (@n < 10) { 
;       @n 
;     } sino { 
;       ((@n ~ ((@n / 10) * 10)) + evaluar @sumarDigitos((@n / 10)) finEval) 
;     }
;   };
; ) {
;   evaluar @sumarDigitos(147) finEval
; }
; Resultado esperado: 12


; b) Factorial de un número n. Ejemplos para n=5 y n=10.
; Código en el lenguaje (Factorial de 5):
; rec (
;   @factorial(@n) = {
;     Si (@n == 0) { 
;       1 
;     } sino { 
;       (@n * evaluar @factorial(sub1(@n)) finEval) 
;     }
;   };
; ) {
;   evaluar @factorial(5) finEval
; }
; Resultado esperado: 120

; Código en el lenguaje (Factorial de 10):
; rec (
;   @factorial(@n) = {
;     Si (@n == 0) { 1 } sino { (@n * evaluar @factorial(sub1(@n)) finEval) }
;   };
; ) {
;   evaluar @factorial(10) finEval
; }
; Resultado esperado: 3628800


; c) @potencia: Calcula la potencia de forma recursiva.
; Código en el lenguaje:
; rec (
;   @potencia(@base, @exponente) = {
;     Si (@exponente == 0) { 
;       1 
;     } sino { 
;       (@base * evaluar @potencia(@base, sub1(@exponente)) finEval) 
;     }
;   };
; ) {
;   evaluar @potencia(4, 2) finEval
; }
; Resultado esperado: 16


; d) @sumaRango: Suma los números en un rango positivo [a, b].
; Código en el lenguaje:
; rec (
;   @sumaRango(@a, @b) = {
;     Si (@a > @b) { 
;       0 
;     } sino { 
;       (@a + evaluar @sumaRango(add1(@a), @b) finEval) 
;     }
;   };
; ) {
;   evaluar @sumaRango(2, 5) finEval
; }
; Resultado esperado: 14


; e) Decorador Simple: @integrantes y @saludar.
; Código en el lenguaje:
; declarar (
;   @integrantes = procedimiento() { "Santiago_y_Jhoimar" };
;   @saludar = procedimiento(@proc) {
;     procedimiento() {
;       ("Hola:" concat evaluar @proc() finEval)
;     }
;   };
; ) {
;   declarar (
;     @decorate = evaluar @saludar(@integrantes) finEval;
;   ) {
;     evaluar @decorate() finEval
;   }
; }
; Resultado esperado: "Hola:Santiago_y_Jhoimar"


; f) Decorador Modificado: Añadir un mensaje al final de la cadena string.
; Código en el lenguaje:
; declarar (
;   @integrantes = procedimiento() { "Santiago_y_Jhoimar" };
;   @saludar = procedimiento(@proc) {
;     procedimiento(@mensajeF) {
;       (("Hola:" concat evaluar @proc() finEval) concat @mensajeF)
;     }
;   };
; ) {
;   declarar (
;     @decorate = evaluar @saludar(@integrantes) finEval;
;   ) {
;     evaluar @decorate("_ProfesoresFLP") finEval
;   }
; }
; Resultado esperado: "Hola:Santiago_y_Jhoimar_ProfesoresFLP"








