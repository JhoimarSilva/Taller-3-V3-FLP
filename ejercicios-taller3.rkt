#lang eopl

;;Santiago Nuñez - 2225625
;;Jhoimar Silva - 2177167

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

;;Especificación léxica

(define lexico
'(
  (espacio (whitespace) skip)
  (comment("%" (arbno (not #\newline))) skip)
  (identificador("@" letter (arbno (or letter digit "?"))) symbol)
  (numero(digit (arbno digit)) number)
  (numero("-" digit (arbno digit)) number)
  (numero(digit(arbno digit) "." digit (arbno digit))number)
  (numero ("-" digit(arbno digit) "." digit (arbno digit))number)
  (texto ((arbno (or letter "," ":" "-" "?")))string)
  ))

;;------------------------------------------------------------------------------------

;;Especificación sintáctica (gramática)
(define gramatica
  '(
    (programa (expresion) un-programa)
    
    (expresion (numero) numero-lit)
    (expresion ("/"  texto "/") texto-lit)
    (expresion (identificador) var-exp)
    (expresion ("(" expresion primitiva-binaria expresion")") primapp-bin-exp)
    (expresion (primitiva-unaria "(" expresion ")") primapp-un-exp)
    (expresion ("Si" expresion "entonces" expresion "sino" expresion "finSi") condicional-exp)
    (expresion ("declarar" "(" (arbno identificador "=" expresion ";") ")" "{" expresion "}") variableLocal-exp)

    (primitiva-binaria ("+") primitiva-suma)
    (primitiva-binaria ("~") primitiva-resta)
    (primitiva-binaria ("*") primitiva-multi)
    (primitiva-binaria ("/") primitiva-div)
    (primitiva-binaria ("concat") primitiva-concat)
    
    (primitiva-unaria ("longitud") primitiva-longitud)
    (primitiva-unaria ("add1") primitiva-add1)
    (primitiva-unaria ("sub1") primitiva-sub1)

    ))

;------------------------------------------------------------------------------------
;Tipos de datos para la sintaxis abstracta de la gramática


(sllgen:make-define-datatypes lexico gramatica)

(define show-the-datatypes
  (lambda () (sllgen:list-define-datatypes lexico gramatica)))


;------------------------------------------------------------------------------------
;El FrontEnd (Análisis léxico (scanner) y sintáctico (parser) integrados)

(define scan&parse
  (sllgen:make-string-parser lexico gramatica))

;El Analizador Léxico (Scanner)

(define just-scan
  (sllgen:make-string-scanner lexico gramatica))

;El Interpretador (FrontEnd + Evaluación + señal para lectura ):

(define interpretador
  (sllgen:make-rep-loop "--> "
    (lambda (pgm) (evaluar-programa  pgm))
    (sllgen:make-stream-parser 
      lexico
      gramatica)))

;------------------------------------------------------------------------------------

; función que evalúa un programa teniendo en cuenta un ambiente dado (se inicializa dentro del programa)
(define evaluar-programa
  (lambda (pgm)
    (cases programa pgm
      (un-programa (exp)
                 (evaluar-expresion exp (init-env))))))

;------------------------------------------------------------------------------------

; Evalua la expresión en el ambiente de entrada
(define evaluar-expresion
 (lambda (exp env)
   (cases expresion exp
     (numero-lit (num) num)
     (texto-lit (txt) (substring txt 1 (- (string-length txt) 1)))
     (var-exp (id) (buscar-variable env id))
     (primapp-bin-exp (exp1 prim-binaria exp2) (aplicar-primitiva-binaria prim-binaria (evaluar-expresion exp1 env) (evaluar-expresion exp2 env)))
     (primapp-un-exp (prim-unaria exp) (aplicar-primitiva-unaria prim-unaria (evaluar-expresion exp env)))
     (condicional-exp (test-exp true-exp false-exp)
      (if (valor-verdad? (evaluar-expresion test-exp env))
         (evaluar-expresion true-exp env)
         (evaluar-expresion false-exp env)))
    (variableLocal-exp (ids exps cuerpo)
      (let ((args (eval-exps exps env)))
        (evaluar-expresion cuerpo (extend-env ids args env))))
;      (procedimiento-ex (ids cuerpo) (cerradura ids cuerpo env))
;      (app-exp (exp exps)
;        (let ((proc (evaluar-expresion exp env)) (args (eval-exps exps env)))
;          (if (procVal? proc)
;              (apply-procedure proc args)
;              (eopl:error 'evaluar-expresion "Attempt to apply non-procedure ~s" proc))))
;      (rec-exp (proc-names idss bodies bodyletrec)
;        (evaluar-expresion bodyletrec
;        (extend-env-recursively proc-names idss bodies env)))
    )
   )
  )

;------------------------------------------------------------------------------------

;función que busca un símbolo en un ambiente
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

; Funciones auxiliares para evaluar procedimiento-ex's
(define-datatype procVal procVal?
  (cerradura
    (lista-ID (list-of symbol?))
    (exp expresion?)
    (amb ambiente?)
  )
)

(define apply-procedure
  (lambda (proc args)
    (cases procVal proc
      (cerradura (ids body env)
               (evaluar-expresion body (extend-env ids args env))))))

; Funcion que aplica las operaciones unarias (las del tipo primitiva-unaria)
(define aplicar-primitiva-unaria
  (lambda (t-primitiva-unaria exp-1)
    (cases primitiva-unaria t-primitiva-unaria
      (primitiva-longitud () (string-length exp-1))
      (primitiva-add1 () (+ exp-1 1))
      (primitiva-sub1 () (- exp-1 1))
    )
  )
)

; Funciones auxiliar para encontrar la posición de un símboloen la lista de símbolos de unambiente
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

;------------------------------------------------------------------------------------
;;Ambiente

;definición del tipo de dato ambiente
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

;función que crea un ambiente vacío
(define empty-env  
  (lambda ()
    (empty-env-record)))

;función que crea un ambiente extendido
(define extend-env
  (lambda (syms vals env)
    (extended-env-record syms vals env)))

; Ambiente inicial
(define init-env
  (lambda ()
    (extend-env
     '(@a @b @c @d @e)
     '(1 2 3 "hola" "FLP")
     (empty-env))))

















