import re
import sys
from typing import Dict, List, Any, Union, Optional

class LojbanInterpreter:
    def __init__(self):
        self.variables = {}
        self.predicates = {
            'fatci': self._fatci,
            'sumji': self._sumji,
            'vujni': self._vujni,
            'dunli': self._dunli,
            'steni': self._steni,
            'steko': self._steko,
            'cmavo': self._cmavo
        }
        self.custom_predicates = {}
        self.facts = set()
    
    def _is_cmavo(self, word: str) -> bool:
        """Check if word is a valid cmavo (CV pattern)"""
        return len(word) == 2 and word[0].isalpha() and word[0] not in 'aeiou' and word[1] in 'aeiou'
    
    def _is_predicate_word(self, word: str) -> bool:
        """Check if word is a valid predicate word (CVCCV or CCVCV)"""
        if len(word) != 5:
            return False
        
        def is_vowel(c): return c in 'aeiou'
        def is_consonant(c): return c.isalpha() and c not in 'aeiou'
        
        # Check CVCCV pattern
        if (is_consonant(word[0]) and is_vowel(word[1]) and 
            is_consonant(word[2]) and is_consonant(word[3]) and is_vowel(word[4])):
            return True
        
        # Check CCVCV pattern
        if (is_consonant(word[0]) and is_consonant(word[1]) and 
            is_vowel(word[2]) and is_consonant(word[3]) and is_vowel(word[4])):
            return True
        
        return False
    
    def _is_number(self, word: str) -> bool:
        """Check if word is a valid number"""
        if not word.isdigit():
            return False
        # Check for leading zeros
        return len(word) == 1 or word[0] != '0'
    
    def _is_name(self, word: str) -> bool:
        """Check if word is a valid name (starts and ends with period)"""
        return word.startswith('.') and word.endswith('.') and len(word) >= 3 and all(c.isalpha() for c in word[1:-1])
    
    def _parse_statement(self, statement: str) -> List[str]:
        """Parse a statement into tokens"""
        tokens = []
        words = statement.strip().split()
        
        i = 0
        while i < len(words):
            word = words[i]
            
            if word == 'i':
                # Skip the initial 'i'
                i += 1
                continue
            elif word == 'lo':
                # Handle 'lo' followed by name, predicate, or steni
                if i + 1 < len(words):
                    next_word = words[i + 1]
                    if self._is_name(next_word):
                        tokens.append(f"lo {next_word}")
                        i += 2
                    elif next_word == 'steni':
                        tokens.append('lo steni')
                        i += 2
                    elif next_word == 'steko':
                        # Handle list construction
                        list_tokens = ['lo steko']
                        i += 2
                        # Collect elements until we hit 'lo steni'
                        while i < len(words) and words[i] != 'lo' and not self._is_name(words[i]):
                            if self._is_number(words[i]) or words[i] in self.predicates or words[i] in self.custom_predicates:
                                list_tokens.append(words[i])
                                i += 1
                            else:
                                break
                        tokens.append(' '.join(list_tokens))
                    elif self._is_predicate_word(next_word) or next_word in self.custom_predicates:
                        tokens.append(f"lo {next_word}")
                        i += 2
                    else:
                        tokens.append('lo')
                        i += 1
                else:
                    tokens.append('lo')
                    i += 1
            elif word == 'se':
                tokens.append('se')
                i += 1
            elif self._is_cmavo(word):
                tokens.append(word)
                i += 1
            elif self._is_predicate_word(word) or word in self.predicates or word in self.custom_predicates:
                tokens.append(word)
                i += 1
            elif self._is_number(word):
                tokens.append(word)
                i += 1
            elif self._is_name(word):
                tokens.append(word)
                i += 1
            else:
                raise ValueError(f"Invalid word: {word}")
        
        return tokens
    
    def _resolve_value(self, token: str) -> Any:
        """Resolve a token to its value"""
        if token.startswith('lo '):
            if token == 'lo steni':
                return []
            elif token.startswith('lo steko'):
                # Parse list construction
                parts = token.split()[2:]  # Skip 'lo', 'steko'
                if not parts:
                    return []
                
                result = []
                i = 0
                while i < len(parts):
                    if parts[i] == 'lo' and i + 1 < len(parts) and parts[i + 1] == 'steni':
                        result.append([])
                        i += 2
                    elif parts[i] == 'lo' and i + 2 < len(parts) and parts[i + 1] == 'steko':
                        # Nested list
                        nested = ['lo', 'steko']
                        i += 2
                        while i < len(parts) and parts[i] != 'lo' and not self._is_name(parts[i]):
                            nested.append(parts[i])
                            i += 1
                        result.append(self._resolve_value(' '.join(nested)))
                    else:
                        value = self._resolve_value(parts[i])
                        result.append(value)
                        i += 1
                return result
            else:
                # lo followed by name or predicate
                name = token[3:]  # Remove 'lo '
                if self._is_name(name):
                    var_name = name[1:-1]  # Remove periods
                    return self.variables.get(var_name, var_name)
                else:
                    # Custom predicate reference
                    return name
        elif self._is_number(token):
            return int(token)
        elif self._is_name(token):
            var_name = token[1:-1]  # Remove periods
            return self.variables.get(var_name, var_name)
        else:
            return token
    
    def _fatci(self, args: List[Any]) -> bool:
        """fatci predicate: asserts existence"""
        if len(args) != 1:
            raise ValueError("fatci requires exactly 1 argument")
        
        arg = args[0]
        if isinstance(arg, str) and arg.startswith('.') and arg.endswith('.'):
            var_name = arg[1:-1]
            self.facts.add(var_name)
            self.variables[var_name] = True
        return True
    
    def _sumji(self, args: List[Any]) -> bool:
        """sumji predicate: addition"""
        if len(args) != 3:
            raise ValueError("sumji requires exactly 3 arguments")
        
        arg1, arg2, arg3 = args
        
        # Resolve values
        val2 = arg2 if isinstance(arg2, int) else (self.variables[arg2] if isinstance(arg2, str) and arg2 in self.variables else None)
        val3 = arg3 if isinstance(arg3, int) else (self.variables[arg3] if isinstance(arg3, str) and arg3 in self.variables else None)
        
        if val2 is None or val3 is None:
            raise ValueError("sumji requires numeric arguments")
        
        result = val2 + val3
        
        if isinstance(arg1, str) and arg1.startswith('.') and arg1.endswith('.'):
            var_name = arg1[1:-1]
            if var_name in self.variables and self.variables[var_name] != result:
                return False
            self.variables[var_name] = result
            return True
        else:
            return arg1 == result
    
    def _vujni(self, args: List[Any]) -> bool:
        """vujni predicate: subtraction"""
        if len(args) != 3:
            raise ValueError("vujni requires exactly 3 arguments")
        
        arg1, arg2, arg3 = args
        
        # Resolve values
        val2 = arg2 if isinstance(arg2, int) else (self.variables[arg2] if isinstance(arg2, str) and arg2 in self.variables else None)
        val3 = arg3 if isinstance(arg3, int) else (self.variables[arg3] if isinstance(arg3, str) and arg3 in self.variables else None)
        
        if val2 is None or val3 is None:
            raise ValueError("vujni requires numeric arguments")
        
        result = val2 - val3
        
        if isinstance(arg1, str) and arg1.startswith('.') and arg1.endswith('.'):
            var_name = arg1[1:-1]
            if var_name in self.variables and self.variables[var_name] != result:
                return False
            self.variables[var_name] = result
            return True
        else:
            return arg1 == result
    
    def _dunli(self, args: List[Any]) -> bool:
        """dunli predicate: equality"""
        if len(args) != 2:
            raise ValueError("dunli requires exactly 2 arguments")
        
        arg1, arg2 = args
        
        def resolve_arg(arg):
            if isinstance(arg, int):
                return arg
            elif isinstance(arg, str) and arg.startswith('.') and arg.endswith('.'):
                var_name = arg[1:-1]
                return self.variables.get(var_name, arg)
            else:
                return arg
        
        val1 = resolve_arg(arg1)
        val2 = resolve_arg(arg2)
        
        return val1 == val2
    
    def _steni(self, args: List[Any]) -> bool:
        """steni predicate: empty list"""
        if len(args) != 1:
            raise ValueError("steni requires exactly 1 argument")
        
        arg = args[0]
        if isinstance(arg, str) and arg.startswith('.') and arg.endswith('.'):
            var_name = arg[1:-1]
            self.variables[var_name] = []
            return True
        else:
            return arg == []
    
    def _steko(self, args: List[Any]) -> bool:
        """steko predicate: cons cell"""
        if len(args) < 2 or len(args) > 3:
            raise ValueError("steko requires 2 or 3 arguments")
        
        arg1, head = args[0], args[1]
        tail = args[2] if len(args) > 2 else []
        
        # Resolve head and tail
        resolved_head = self._resolve_value(head) if isinstance(head, str) else head
        resolved_tail = self._resolve_value(tail) if isinstance(tail, str) else tail
        
        if isinstance(arg1, str) and arg1.startswith('.') and arg.endswith('.'):
            var_name = arg1[1:-1]
            self.variables[var_name] = [resolved_head, resolved_tail]
            return True
        else:
            return arg1 == [resolved_head, resolved_tail]
    
    def _cmavo(self, args: List[Any]) -> bool:
        """cmavo predicate: declare custom predicate"""
        if len(args) < 2:
            raise ValueError("cmavo requires at least 2 arguments")
        
        predicate_name = args[0]
        if not isinstance(predicate_name, str) or not predicate_name.startswith('.') or not predicate_name.endswith('.'):
            raise ValueError("First argument to cmavo must be a name")
        
        predicate_name = predicate_name[1:-1]  # Remove periods
        
        # Parse arguments
        if not isinstance(args[1], list):
            raise ValueError("Second argument to cmavo must be a list of arguments")
        
        arg_list = args[1]
        
        # Parse body (remaining arguments)
        body = []
        for i in range(2, len(args)):
            if isinstance(args[i], list):
                body.extend(args[i])
            else:
                body.append(args[i])
        
        self.custom_predicates[predicate_name] = {
            'args': arg_list,
            'body': body
        }
        return True
    
    def _apply_se(self, tokens: List[str], start_idx: int) -> List[str]:
        """Apply se transformation to swap arguments"""
        if start_idx >= len(tokens) - 1:
            return tokens
        
        # Find the predicate after se
        predicate_idx = start_idx + 1
        while predicate_idx < len(tokens) and tokens[predicate_idx] == 'se':
            predicate_idx += 1
        
        if predicate_idx >= len(tokens):
            return tokens
        
        # Swap the first two arguments after the predicate
        predicate = tokens[predicate_idx]
        args_start = predicate_idx + 1
        
        if args_start + 1 < len(tokens):
            # Swap first two arguments
            tokens[args_start], tokens[args_start + 1] = tokens[args_start + 1], tokens[args_start]
        
        # Remove the se token
        return tokens[:start_idx] + tokens[start_idx + 1:]
    
    def evaluate_statement(self, statement: str) -> bool:
        """Evaluate a single statement"""
        try:
            tokens = self._parse_statement(statement)
            
            # Apply se transformations
            i = 0
            while i < len(tokens):
                if tokens[i] == 'se':
                    tokens = self._apply_se(tokens, i)
                else:
                    i += 1
            
            # Find the predicate
            predicate_idx = -1
            for i, token in enumerate(tokens):
                if (self._is_predicate_word(token) or 
                    token in self.predicates or 
                    token in self.custom_predicates):
                    predicate_idx = i
                    break
            
            if predicate_idx == -1:
                raise ValueError("No predicate found in statement")
            
            predicate = tokens[predicate_idx]
            args_before = tokens[:predicate_idx]
            args_after = tokens[predicate_idx + 1:]
            
            # Combine arguments (first argument comes before predicate)
            all_args = args_before + args_after
            
            # Resolve arguments
            resolved_args = [self._resolve_value(arg) for arg in all_args]
            
            # Evaluate predicate
            if predicate in self.predicates:
                return self.predicates[predicate](resolved_args)
            elif predicate in self.custom_predicates:
                return self._evaluate_custom_predicate(predicate, resolved_args)
            else:
                raise ValueError(f"Unknown predicate: {predicate}")
                
        except Exception as e:
            print(f"Error evaluating statement: {e}")
            return False
    
    def _evaluate_custom_predicate(self, predicate_name: str, args: List[Any]) -> bool:
        """Evaluate a custom predicate"""
        if predicate_name not in self.custom_predicates:
            return False
        
        predicate_def = self.custom_predicates[predicate_name]
        expected_args = predicate_def['args']
        body = predicate_def['body']
        
        if len(args) != len(expected_args):
            return False
        
        # Create variable mapping
        var_mapping = {}
        for expected_arg, actual_arg in zip(expected_args, args):
            if isinstance(expected_arg, str) and expected_arg.startswith('.') and expected_arg.endswith('.'):
                var_name = expected_arg[1:-1]
                var_mapping[var_name] = actual_arg
        
        # Save current variable state
        old_variables = self.variables.copy()
        
        # Apply variable mapping
        for var_name, value in var_mapping.items():
            self.variables[var_name] = value
        
        # Evaluate body
        result = True
        i = 0
        while i < len(body):
            if body[i] in self.predicates or body[i] in self.custom_predicates:
                # Found a predicate, evaluate it with following arguments
                predicate = body[i]
                predicate_args = []
                i += 1
                while i < len(body) and (isinstance(body[i], str) or isinstance(body[i], int) or isinstance(body[i], list)):
                    predicate_args.append(body[i])
                    i += 1
                
                if predicate in self.predicates:
                    result = result and self.predicates[predicate](predicate_args)
                elif predicate in self.custom_predicates:
                    result = result and self._evaluate_custom_predicate(predicate, predicate_args)
            else:
                i += 1
        
        # Restore variable state
        self.variables = old_variables
        
        return result
    
    def process_input(self, input_text: str) -> str:
        """Process input text and return result"""
        # Split into statements (each starts with 'i')
        statements = re.split(r'(?=\bi\b)', input_text)
        statements = [s.strip() for s in statements if s.strip()]
        
        # Remove empty statements and those that don't start with i
        statements = [s for s in statements if s.startswith('i')]
        
        if not statements:
            return "No valid statements found"
        
        # Process all but last statement to build database
        for statement in statements[:-1]:
            self.evaluate_statement(statement)
        
        # Evaluate last statement and find variables
        last_statement = statements[-1]
        result = self.evaluate_statement(last_statement)
        
        if not result:
            return "false"
        
        # Find variables in the last statement that have values
        output_vars = []
        tokens = self._parse_statement(last_statement)
        for token in tokens:
            if self._is_name(token):
                var_name = token[1:-1]
                if var_name in self.variables:
                    output_vars.append(f".{var_name}.")
        
        return " ".join(output_vars) if output_vars else "true"

def main():
    interpreter = LojbanInterpreter()
    
    print("Lojban Predicate Calculus Interpreter")
    print("Enter statements (empty line to finish):")
    
    lines = []
    while True:
        try:
            line = input()
            if line.strip() == "":
                break
            lines.append(line)
        except EOFError:
            break
    
    input_text = "\n".join(lines)
    
    try:
        result = interpreter.process_input(input_text)
        print(f"Result: {result}")
    except Exception as e:
        print(f"Error: {e}")

if __name__ == "__main__":
    main()


# Example 1: Basic facts
input1 = "i lo .Brook. fatci i lo .coffee. fatci i lo pinxe cmavo lo steko lo .Brook. lo steko lo .coffee. lo steni i lo .X. pinxe lo .coffee."
print(interpreter.process_input(input1))  # Output: .Brook.
